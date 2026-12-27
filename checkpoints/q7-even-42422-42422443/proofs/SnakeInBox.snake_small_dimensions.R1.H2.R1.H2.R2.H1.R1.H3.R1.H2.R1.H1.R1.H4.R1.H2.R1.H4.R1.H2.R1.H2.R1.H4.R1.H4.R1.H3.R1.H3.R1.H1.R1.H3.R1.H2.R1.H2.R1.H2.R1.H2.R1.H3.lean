import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s19306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139653412798566) (lf 90117) (lf 90117)) (node (lf 3959857203) (lf 7010483408616565243930) (lf 3959857203) (lf 3959857203)) (lf 53332287332377) (lf 3227973)) (node (node (lf 9664831620) (lf 927843786141843514) (lf 9664831620) (lf 9664831620)) (node (lf 1116994424494424216) (lf 8191291214212866113584) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 12986944728738600517664) (lf 3506559)) (node (node (lf 3825410069) (lf 96766418878476) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115941660810297348) (lf 122059750096976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 958547) (lf 102263507550266)) (node (node (lf 10847144904496058220550) (lf 120955809267726) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 999913480378695822) (lf 1711436586065756252) (lf 11677630510))) (node (node (node (lf 1335443) (lf 139646433067052) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 114359544709146) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1117015867454570696) (lf 3473749)) (node (node (lf 3288473613) (lf 8322187340) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860085) (lf 8117540271112959230008) (lf 68723570860085) (lf 68723570860085)) (lf 1013431976446263456) (lf 688133)) (node (node (lf 12550627475) (lf 8117234003248553295886) (lf 12550627475) (lf 12550627475)) (lf 7896134315035445444742) (lf 8389599349) (lf 113258623959118)) (node (node (lf 7046897705) (lf 7969822183543728963604) (lf 7046897705) (lf 7046897705)) (lf 5704933395) (lf 3514795) (lf 12482936890))) (node (node (node (lf 581639) (lf 837765196524503086) (lf 581639) (lf 581639)) (node (lf 12819308723) (lf 104464342564896) (lf 12819308723) (lf 12819308723)) (lf 68725987057749) (lf 3424613)) (node (node (lf 1812111379) (lf 8265105228598277226574) (lf 1812111379) (lf 1812111379)) (node (lf 8523341871) (lf 114361826410556) (lf 8523341871) (lf 8523341871)) (lf 135255501365446) (lf 17046683653)) (node (node (lf 4228079631) (lf 84671925010446) (lf 4228079631) (lf 4228079631)) (lf 14564270279) (lf 7986798679) (lf 1117010364258517078)) (node (node (lf 26941055082509) (lf 7010456384819777716246) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3195157) (lf 13825114190))) (node (node (node (lf 1253521) (lf 1035923580129165358) (lf 1253521) (lf 1253521)) (node (lf 1107989974287270038) (lf 8117360117232259432486) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 17114603743) (lf 3424633)) (node (node (lf 810731505810817156) (lf 1035945570361720918) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094107681) (lf 8117459212916736180292) (lf 4094107681) (lf 4094107681)) (lf 909355) (lf 837765197128482862)) (node (node (lf 123156108083344) (lf 8191201123528620867598) (lf 123156108083344) (lf 123156108083344)) (lf 12249052438445024641036) (lf 13872496542763149099064) (lf 12080021548)) (node (node (lf 97318524477583) (lf 101165136543766) (lf 97318524477583) (lf 97318524477583)) (lf 118211661586583) (lf 3440943) (lf 14362116182)))) (node (node (node (node (lf 155659) (lf 95663149137964) (lf 155659) (lf 155659)) (node (lf 12148170915) (lf 90170288537626) (lf 12148170915) (lf 12148170915)) (lf 66526963769369) (lf 3211591)) (node (node (lf 5301985295) (lf 1008908577824047162) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 122057602613296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123710025212065) (lf 1089580)) (node (node (lf 5973155865) (lf 103363488743436) (lf 5973155865) (lf 5973155865)) (node (lf 13423386756) (lf 127558247841886) (lf 13423386756) (lf 13423386756)) (lf 974899) (lf 8926298188)) (node (node (lf 15503581351) (lf 6789077440436839301140) (lf 15503581351) (lf 15503581351)) (lf 44535523155985) (lf 14020088513050675216444) (lf 126455514972206))) (node (node (node (lf 1089541) (lf 8322187308) (lf 1089541) (lf 1089541)) (node (lf 134702859493557) (lf 6789140497428692369440) (lf 134702859493557) (lf 134702859493557)) (lf 1117015867454455960) (lf 3178841)) (node (node (lf 9731956877) (lf 117656066375756) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 7231979464182001549372) (lf 8389107757) (lf 8389107757)) (lf 57731139018789) (lf 15033491552)) (node (node (lf 2214813711) (lf 5903633721598635327502) (lf 2214813711) (lf 2214813711)) (lf 1646665) (lf 8389566565) (lf 117656670355540)) (node (node (lf 15637749927) (lf 7969840197942238478356) (lf 15637749927) (lf 15637749927)) (lf 1728707) (lf 3211529) (lf 136351925076026))) (node (node (node (lf 1630343) (lf 1008901980485681198) (lf 1630343) (lf 1630343)) (node (lf 12819308695) (lf 8191327234213792120864) (lf 12819308695) (lf 12819308695)) (lf 1826911) (lf 3424615)) (node (node (lf 12013707411) (lf 1008919572940324942) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 120958896275516) (lf 8523341883) (lf 8523341883)) (lf 66527500755045) (lf 95666437472300)) (node (node (lf 6375530511) (lf 8191075022739054264334) (lf 6375530511) (lf 6375530511)) (lf 15638012101) (lf 2040055) (lf 1117015861816655968)) (node (node (lf 11068316686594672508940) (lf 6936696430122569564182) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 48934106488855) (lf 3326229) (lf 126457662455886))) (node (node (node (lf 1646745) (lf 1035926877187440692) (lf 1646745) (lf 1646745)) (node (lf 1515577) (lf 103365233573926) (lf 1515577) (lf 1515577)) (lf 14967038159) (lf 3375485)) (node (node (lf 98966248267908) (lf 1035951067919859808) (lf 98966248267908) (lf 98966248267908)) (node (lf 1441185969646010400) (lf 118760409858116) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 8523735143) (lf 963865986695086126)) (node (node (lf 11208532131) (lf 8191210130727875624974) (lf 11208532131) (lf 11208532131)) (lf 52232238784527) (lf 136905641238745) (lf 688172)) (node (node (lf 96768768655502) (lf 8191201127926667378710) (lf 96768768655502) (lf 96768768655502)) (lf 8191327264458147414166) (lf 3424565) (lf 139652339056726)))) (node (node (node (node (lf 1138821) (lf 1008905279020367916) (lf 1138821) (lf 1138821)) (node (lf 1466515) (lf 96767358402586) (lf 1466515) (lf 1466515)) (lf 103972048137830297449857048) (lf 3490127)) (node (node (lf 7600842263877932630150) (lf 963883575726948428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855787295844221082) (lf 103366441533496) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709890961617) (lf 12080021511)) (node (node (lf 14563877015) (lf 8117459182130410602508) (lf 14563877015) (lf 14563877015)) (lf 98531217821732469624815622) (lf 2023669) (lf 8322121733)) (node (node (lf 3288670247) (lf 6789122476433113088020) (lf 3288670247) (lf 3288670247)) (lf 12396644407632368042000) (lf 14093884496544902529086) (lf 102266661453876))) (node (node (node (lf 565253) (lf 123152013983788) (lf 565253) (lf 565253)) (node (lf 134702859460757) (lf 6936804522011184791584) (lf 134702859460757) (lf 134702859460757)) (lf 14967005339) (lf 3342681)) (node (node (lf 10805715085) (lf 1144037459110920268) (lf 10805715085) (lf 10805715085)) (node (lf 12685099188) (lf 8191210156016643063868) (lf 12685099188) (lf 12685099188)) (lf 1892455) (lf 15435874311)) (node (node (lf 4228128791) (lf 7305586271203111387150) (lf 4228128791) (lf 4228128791)) (lf 7047028807) (lf 7852564533) (lf 136348368306260)) (node (node (lf 12416589993) (lf 107762072190996) (lf 12416589993) (lf 12416589993)) (lf 51133264076869) (lf 3326217) (lf 688204))) (node (node (node (lf 598057) (lf 1144009971320061998) (lf 598057) (lf 598057)) (node (lf 16577405079) (lf 127554087092256) (lf 16577405079) (lf 16577405079)) (lf 6510338127) (lf 3457387)) (node (node (lf 14161207443) (lf 9371981930616901648462) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866543) (lf 107764890763326) (lf 140200551866543) (lf 140200551866543)) (lf 66527500738601) (lf 8926167084)) (node (node (lf 10551960982613844508686) (lf 8191102044336818536462) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 8560262142083443769540) (lf 16577781975) (lf 8926494820)) (node (node (lf 34637904994319) (lf 87970996813846) (lf 34637904994319) (lf 34637904994319)) (lf 122610110882003) (lf 3490079) (lf 14362001492))) (node (node (node (lf 1812045835) (lf 1008905280899776564) (lf 1812045835) (lf 1812045835)) (node (lf 8120639513) (lf 101166881374256) (lf 8120639513) (lf 8120639513)) (lf 1843297) (lf 3473789)) (node (node (lf 14429642899) (lf 81373255860236) (lf 14429642899) (lf 14429642899)) (node (lf 4765294659) (lf 8117504250012521594950) (lf 4765294659) (lf 4765294659)) (lf 8523735087) (lf 95666438111278)) (node (node (lf 55528894341157) (lf 8191237152325639897102) (lf 55528894341157) (lf 55528894341157)) (lf 100949364644900102929465358) (lf 1121531563521933528) (lf 15435874348)) (node (node (lf 1450033) (lf 8191237156723686408214) (lf 1450033) (lf 1450033)) (lf 9076798001593970114710) (lf 3473723) (lf 15033401440)))) (node (node (node (node (lf 1597575) (lf 123151745384492) (lf 1597575) (lf 1597575)) (node (lf 33538930286629) (lf 103364428267546) (lf 33538930286629) (lf 33538930286629)) (lf 136903762043081) (lf 3342673)) (node (node (lf 1140973581) (lf 1144027563506122828) (lf 1140973581) (lf 1140973581)) (node (lf 4094124085) (lf 8117450199120411656248) (lf 4094124085) (lf 4094124085)) (lf 1013431976714764496) (lf 13825064965)) (node (node (lf 12416458905) (lf 118756651761676) (lf 12416458905) (lf 12416458905)) (lf 118211393151171) (lf 2023603) (lf 139647037456460)) (node (node (lf 3825541157) (lf 7231862348601457147924) (lf 3825541157) (lf 3825541157)) (lf 15101206729) (lf 17114775774) (lf 123157382692916))) (node (node (node (lf 1613957) (lf 126452159529004) (lf 1613957) (lf 1613957)) (node (lf 9002857885867424759956) (lf 8191201133424225517600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14765670554) (lf 3490145)) (node (node (lf 14027071633) (lf 1144040757645852748) (lf 14027071633) (lf 14027071633)) (node (lf 4228341807) (lf 107764756545596) (lf 4228341807) (lf 4228341807)) (lf 108203214755541699262988326) (lf 1015813)) (node (node (lf 6375858209) (lf 5903651735997144842254) (lf 6375858209) (lf 6375858209)) (lf 7047094345) (lf 8121147495) (lf 8322187271)) (node (node (lf 3959791659) (lf 120956211920916) (lf 3959791659) (lf 3959791659)) (lf 102762974726248130400632900) (lf 3293453) (lf 15435874380))) (node (node (node (lf 1187973) (lf 1144009971320127534) (lf 1187973) (lf 1187973)) (node (lf 16577454231) (lf 101166076067876) (lf 16577454231) (lf 16577454231)) (lf 8523604055) (lf 3424627)) (node (node (lf 10182836929063844724740) (lf 1008923970986836054) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228325425) (lf 118760007204926) (lf 4228325425) (lf 4228325425)) (lf 16712016041) (lf 136348368306220)) (node (node (lf 10805772432) (lf 96766553096206) (lf 10805772432) (lf 10805772432)) (lf 44535388872717) (lf 66527500640313) (lf 126452763689062)) (node (node (lf 91277957943850287122169894) (lf 8117360108436166410262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 122610110881943) (lf 3375405) (lf 16643981396))) (node (node (node (lf 9887652990688889487364) (lf 1008908577555447866) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16711622825) (lf 104465416306736) (lf 16711622825) (lf 16711622825)) (lf 53332555800657) (lf 3383707)) (node (node (lf 2214797335) (lf 87970325725196) (lf 2214797335) (lf 2214797335)) (node (lf 115462010077379) (lf 8191327260602071187536) (lf 115462010077379) (lf 115462010077379)) (lf 1712305) (lf 98962757812231)) (node (node (lf 98967120789636) (lf 108861181181966) (lf 98967120789636) (lf 98967120789636)) (lf 122609573945487) (lf 1121530463204868280) (lf 98967723868206)) (node (node (lf 11879702697) (lf 114359276273686) (lf 11879702697) (lf 11879702697)) (lf 48934106603545) (lf 3440961) (lf 1015908))))) (node (node (node (node (node (lf 90119) (lf 16644014200) (lf 90119) (lf 90119)) (node (lf 3959840803) (lf 7305631313796454940698) (lf 3959840803) (lf 3959840803)) (lf 66526426865737) (lf 3260741)) (node (node (lf 1171471) (lf 963872580610719802) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 114361021104176) (lf 1531963) (lf 1531963)) (lf 12986944728738600452128) (lf 3539327)) (node (node (lf 5972893717) (lf 101164465455116) (lf 5972893717) (lf 5972893717)) (node (lf 97926681115943860034904068) (lf 120960775323736) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 958515) (lf 102263507681338)) (node (node (lf 10847144907794660253702) (lf 122055320911886) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 122059683840142) (lf 1711436586065756220) (lf 117659421818926))) (node (node (node (lf 1597587) (lf 113255335444524) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 118757591285786) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1008925627905540248) (lf 3490133)) (node (node (lf 5435957261) (lf 139646433132620) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860077) (lf 120958627840056) (lf 68723570860077) (lf 68723570860077)) (lf 1013430876934635680) (lf 14362386518)) (node (node (lf 12550627467) (lf 8191020979543525720078) (lf 12550627467) (lf 12550627467)) (lf 8486430125394151096454) (lf 8121131109) (lf 1035941172919189582)) (node (node (lf 11342766245) (lf 8117396136133673811988) (lf 11342766245) (lf 11342766245)) (lf 1761491) (lf 3547567) (lf 117660227125306))) (node (node (node (lf 1171591) (lf 9371783754641110941742) (lf 1171591) (lf 1171591)) (node (lf 12416606375) (lf 107762877497376) (lf 12416606375) (lf 12416606375)) (lf 68725987057741) (lf 3457381)) (node (node (lf 1812127763) (lf 8486466157483194499150) (lf 1812127763) (lf 1812127763)) (node (lf 1040447) (lf 8117540273311982485564) (lf 1040447) (lf 1040447)) (lf 135255501365414) (lf 17046741118)) (node (node (lf 6375563279) (lf 6936696425724523053070) (lf 6375563279) (lf 6375563279)) (lf 15638012103) (lf 17114800375) (lf 1144031962157006934)) (node (node (lf 33538393350157) (lf 7305604289999667413014) (lf 33538393350157) (lf 33538393350157)) (lf 52232775721043) (lf 3227925) (lf 117661569302606))) (node (node (node (lf 1384593) (lf 9371981913024715604014) (lf 1384593) (lf 1384593)) (node (lf 1107986675349635222) (lf 96768163708966) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 123710025162959) (lf 3449251)) (node (node (lf 83572884127876) (lf 9371981935014948159574) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094042145) (lf 8191246189211708604484) (lf 4094042145) (lf 4094042145)) (lf 811051) (lf 95666437718062)) (node (node (lf 123156108083344) (lf 103363622961166) (lf 123156108083344) (lf 123156108083344)) (lf 1695823) (lf 136905775456473) (lf 12482723884)) (node (node (lf 105015240155279) (lf 7010609507207108591638) (lf 105015240155279) (lf 105015240155279)) (lf 122609976533143) (lf 3457327) (lf 126458199326806)))) (node (node (node (node (lf 286731) (lf 1008901980485435436) (lf 286731) (lf 286731)) (node (lf 12148170899) (lf 8117315074638915878938) (lf 12148170899) (lf 12148170899)) (lf 103971162662587912732344344) (lf 3227975)) (node (node (lf 81605370723237347941498886) (lf 8486511182484352008250) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105016045559963) (lf 127555160834096) (lf 105016045559963) (lf 105016045559963)) (lf 123710025179345) (lf 1105964)) (node (node (lf 10268893333) (lf 7305793435686459179020) (lf 10268893333) (lf 10268893333)) (lf 1630279) (lf 811059) (lf 6711508999)) (node (node (lf 8486285992611741450374) (lf 7969669061156398088212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 101553310987325458780586000) (lf 1711436585662906428) (lf 136351119769646))) (node (node (node (lf 106501) (lf 139646433132588) (lf 106501) (lf 106501)) (node (lf 101716973625493) (lf 6936714450018637217824) (lf 101716973625493) (lf 101716973625493)) (lf 14967087315) (lf 3211609)) (node (node (lf 10805715087) (lf 1144031961552699468) (lf 10805715087) (lf 10805715087)) (node (lf 68723570810925) (lf 7674701321951836094524) (lf 68723570810925) (lf 68723570810925)) (lf 13134604255219359170628) (lf 1089636)) (node (node (lf 4228128795) (lf 6789077437138304417806) (lf 4228128795) (lf 4228128795)) (lf 4899528773) (lf 8389566549) (lf 123154228576340)) (node (node (lf 11879653541) (lf 8117414150532183326740) (lf 11879653541) (lf 11879653541)) (lf 1728659) (lf 3227913) (lf 12483264570))) (node (node (node (lf 335879) (lf 1035923578652557358) (lf 335879) (lf 335879)) (node (lf 16577454265) (lf 118757993938976) (lf 16577454265) (lf 16577454265)) (lf 69825498701911) (lf 3457383)) (node (node (lf 14161191059) (lf 9150593980134220103758) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 122058407919676) (lf 8523341871) (lf 8523341871)) (lf 57731273498665) (lf 102263507337260)) (node (node (lf 6375858199) (lf 87970459942926) (lf 6375858199) (lf 6375858199)) (lf 14564335817) (lf 17114783975) (lf 126452763508836)) (node (node (lf 1433647) (lf 7305631311597431685142) (lf 1433647) (lf 1433647)) (lf 52232641372183) (lf 3162391) (lf 136353267253326))) (node (node (node (lf 1646761) (lf 1144013269854945332) (lf 1646761) (lf 1646761)) (node (lf 3825639465) (lf 8117423167627042734118) (lf 3825639465) (lf 3825639465)) (lf 17114587351) (lf 3391869)) (node (node (lf 1237015) (lf 1144037459111149664) (lf 1237015) (lf 1237015)) (node (lf 1441185969645944864) (lf 8191345268403510935620) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 7449927759) (lf 95666437914670)) (node (node (lf 97867676287139) (lf 104463134605326) (lf 97867676287139) (lf 97867676287139)) (lf 52232104501263) (lf 136905641238713) (lf 14362001452)) (node (node (lf 104465417232526) (lf 103364159832086) (lf 104465417232526) (lf 104465417232526)) (lf 9076798002144061571222) (lf 3359035) (lf 15033204832)))) (node (node (node (node (lf 1204357) (lf 1008908577555300396) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 101165404979226) (lf 12550824099) (lf 12550824099)) (lf 123709622509769) (lf 3211601)) (node (node (lf 927837190414786694) (lf 1008919572671742028) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103366643826842) (lf 8191210153817619808312) (lf 103366643826842) (lf 103366643826842)) (lf 123709890961569) (lf 12080701492)) (node (node (lf 10805780629) (lf 108861046964236) (lf 10805780629) (lf 10805780629)) (lf 98531217821735768226848774) (lf 2007251) (lf 8926494796)) (node (node (lf 3825541159) (lf 6936696429023057936404) (lf 3825541159) (lf 3825541159)) (lf 123709085573321) (lf 14093884496544902398014) (lf 12080218164))) (node (node (node (lf 1155205) (lf 1035951066443415596) (lf 1155205) (lf 1155205)) (node (lf 134702322458773) (lf 7010591498306157215776) (lf 134702322458773) (lf 134702322458773)) (lf 14899970258) (lf 3318163)) (node (node (lf 11879456909) (lf 126450683117644) (lf 11879456909) (lf 11879456909)) (node (lf 1548474) (lf 104466221613116) (lf 1548474) (lf 1548474)) (lf 57731273252903) (lf 15436144742)) (node (node (lf 6375612439) (lf 8117243010447808053262) (lf 6375612439) (lf 6375612439)) (lf 5436416069) (lf 16712114357) (lf 136347495596039)) (node (node (lf 15637815465) (lf 8191246162823429537812) (lf 15637815465) (lf 15637815465)) (lf 51133264076821) (lf 3195149) (lf 14362001484))) (node (node (node (lf 79791760605869320014184452) (lf 8265069182209072152622) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819259543) (lf 6789194542823244169252) (lf 12819259543) (lf 12819259543)) (lf 8523620447) (lf 3285391)) (node (node (lf 12013756563) (lf 117656066375764) (lf 12013756563) (lf 12013756563)) (node (lf 17114325167) (lf 8191246185913173721150) (lf 17114325167) (lf 17114325167)) (lf 16712016103) (lf 8926298156)) (node (node (lf 10551960982613844475918) (lf 91268994875406) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 5302231115) (lf 2023655) (lf 139646903238756)) (node (node (lf 25841409253391) (lf 8191093041535610290198) (lf 25841409253391) (lf 25841409253391)) (lf 119311441748119) (lf 3309861) (lf 15033172052))) (node (node (node (lf 9597722763) (lf 927843783054819386) (lf 9597722763) (lf 9597722763)) (node (lf 12416622761) (lf 8191201142220318539824) (lf 12416622761) (lf 12416622761)) (lf 53332690018385) (lf 3506557)) (node (node (lf 963853893275631750) (lf 8191029985643268849676) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 8191291226307494019142) (lf 13356277955) (lf 13356277955)) (lf 7449731119) (lf 837768495663366196)) (node (node (lf 88253503491431971867082756) (lf 107761669537806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 100949364644899552838074382) (lf 1121531563521933496) (lf 16643981356)) (node (node (lf 3288719405) (lf 107762206408726) (lf 3288719405) (lf 3288719405)) (lf 1777753) (lf 3350935) (lf 139653010145376)))) (node (node (node (node (lf 1204363) (lf 126450682921004) (lf 1204363) (lf 1204363)) (node (lf 33538930286613) (lf 8191210137324945391642) (lf 33538930286613) (lf 33538930286613)) (lf 136903762043033) (lf 3375445)) (node (node (lf 2214731791) (lf 117653516222540) (lf 2214731791) (lf 2214731791)) (node (lf 4094124077) (lf 107764488110136) (lf 4094124077) (lf 4094124077)) (lf 8302034753247350751392) (lf 13825515598)) (node (node (lf 14563942553) (lf 8191345237617185357836) (lf 14563942553) (lf 14563942553)) (lf 127007486173379) (lf 1728691) (lf 113258623828046)) (node (node (lf 7046766629) (lf 7969732111551181389844) (lf 7046766629) (lf 7046766629)) (lf 15101206673) (lf 17114775742) (lf 12080611380))) (node (node (node (lf 122887) (lf 8264952088618760306734) (lf 122887) (lf 122887)) (node (lf 9002839869819446395028) (lf 103364830920736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14899888282) (lf 3514795)) (node (node (lf 14027202705) (lf 139646433460300) (lf 14027202705) (lf 14027202705)) (node (lf 516155) (lf 7969885255928744820796) (lf 516155) (lf 516155)) (lf 108203214782563297027211302) (lf 1089660)) (node (node (lf 1812127759) (lf 7010456380421731205134) (lf 1812127759) (lf 1812127759)) (lf 7047159881) (lf 8121147479) (lf 139646903238740)) (node (node (lf 3959808043) (lf 122055723565076) (lf 3959808043) (lf 3959808043)) (lf 102762974726248130400632852) (lf 3326221) (lf 16643981388))) (node (node (node (lf 1253509) (lf 8265105211006091182126) (lf 1253509) (lf 1253509)) (node (lf 16577257623) (lf 8191201135623248773156) (lf 16577257623) (lf 16577257623)) (lf 8523604047) (lf 3252619)) (node (node (lf 10182981044251920580612) (lf 8486511197877514797142) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228325409) (lf 120959030493246) (lf 4228325409) (lf 4228325409)) (lf 1117020816129196200) (lf 8926494764)) (node (node (lf 123156108083344) (lf 8191183109130111352846) (lf 123156108083344) (lf 123156108083344)) (lf 51132727140365) (lf 13872496543863466164312) (lf 136348368339064)) (node (node (lf 91277957943850287122169870) (lf 8191147084731138834454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 119311441649815) (lf 3457325) (lf 1015892))) (node (node (node (lf 9887797105876965343236) (lf 1116994970222952506) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711622809) (lf 107763951239216) (lf 16711622809) (lf 16711622809)) (lf 53332555800609) (lf 3408255)) (node (node (lf 3825410071) (lf 8191093036038052151308) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 118761215164496) (lf 1613893) (lf 1613893)) (lf 15638077617) (lf 1035926879268028468)) (node (node (lf 98967322140804) (lf 8117540248023215046670) (lf 98967322140804) (lf 98967322140804)) (lf 122609439662223) (lf 1024123) (lf 102266258800686)) (node (node (lf 11879702673) (lf 120956346138646) (lf 11879702673) (lf 11879702673)) (lf 66526963769431) (lf 3522881) (lf 17046683748))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (node (lf 1482931) (lf 8191075029336124031002) (lf 1482931) (lf 1482931)) (lf 66526426865689) (lf 3342661)) (node (node (lf 3154255887) (lf 8265105217603160948794) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665770) (lf 118759067680816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123710025212121) (lf 117656670355463)) (node (node (lf 3825475609) (lf 7010609501709550452748) (lf 3825475609) (lf 3825475609)) (node (lf 109964384813188) (lf 122060286967896) (lf 109964384813188) (lf 109964384813188)) (lf 974947) (lf 1116994971095728186)) (node (node (lf 15503532199) (lf 127552879132686) (lf 15503532199) (lf 15503532199)) (lf 1712209) (lf 14020088513050675216444) (lf 123156980039726))) (node (node (node (lf 1597603) (lf 1008919572671741996) (lf 1597603) (lf 1597603)) (node (lf 101716973740181) (lf 120956614574106) (lf 101716973740181) (lf 101716973740181)) (lf 1117015867454570648) (lf 3359063)) (node (node (lf 5436088337) (lf 1008923970718318668) (lf 5436088337) (lf 5436088337)) (node (lf 4094074925) (lf 122058139484216) (lf 4094074925) (lf 4094074925)) (lf 827491) (lf 14362001415)) (node (node (lf 102264984453258) (lf 81373390077966) (lf 102264984453258) (lf 102264984453258)) (lf 8486466154191170060422) (lf 8121131093) (lf 1117005966212005966)) (node (node (lf 11879653543) (lf 101165002326036) (lf 11879653543) (lf 11879653543)) (lf 14430134467) (lf 3383707) (lf 123157785346106))) (node (node (node (lf 1237127) (lf 95663149383726) (lf 1237127) (lf 1237127)) (node (lf 12416606359) (lf 108862389141536) (lf 12416606359) (lf 12416606359)) (lf 68725718556749) (lf 3506533)) (node (node (lf 10134659219) (lf 9150548944137946316878) (lf 10134659219) (lf 10134659219)) (node (lf 4228341807) (lf 8191327249606954909756) (lf 4228341807) (lf 4228341807)) (lf 135255433986214) (lf 17046683655)) (node (node (lf 6375858203) (lf 7010483402019495477262) (lf 6375858203) (lf 6375858203)) (lf 14027399365) (lf 16712130791) (lf 123154228609120)) (node (node (lf 33538124849165) (lf 8191048005539336503318) (lf 33538124849165) (lf 33538124849165)) (lf 52232775721031) (lf 3277077) (lf 123159127523406))) (node (node (node (lf 1646737) (lf 1116988373421981742) (lf 1646737) (lf 1646737)) (node (lf 1107989974287171734) (lf 101166210285606) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 140202833862871) (lf 3187075)) (node (node (lf 810731505810817156) (lf 1035951066443448416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825606689) (lf 8191291225207982391364) (lf 3825606689) (lf 3825606689)) (lf 614443) (lf 927837189676056622)) (node (node (lf 1335331) (lf 7969849201842958352398) (lf 1335331) (lf 1335331)) (lf 52232238784583) (lf 136905775456441) (lf 622636)) (node (node (lf 105015105872015) (lf 7305757412386998288406) (lf 105015105872015) (lf 105015105872015)) (lf 135804116066455) (lf 3244337) (lf 136353804124246)))) (node (node (node (node (lf 548875) (lf 1116988373152940076) (lf 548875) (lf 548875)) (node (lf 1532083) (lf 91269800181786) (lf 1532083) (lf 1532083)) (lf 103972048106303450790821912) (lf 3457357)) (node (node (lf 783705509597364358) (lf 1008908579434659898) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015911276699) (lf 7231970454783723536440) (lf 105015911276699) (lf 105015911276699)) (lf 123710025179297) (lf 11678031918)) (node (node (lf 10805780631) (lf 8191237151226128269324) (lf 10805780631) (lf 10805780631)) (lf 56630687948871) (lf 679987) (lf 126452763508812)) (node (node (lf 1384489) (lf 84672327663636) (lf 1384489) (lf 1384489)) (lf 12396576851988690042896) (lf 2089087) (lf 11677958190))) (node (node (node (lf 172037) (lf 1008923970718318636) (lf 172037) (lf 172037)) (node (lf 134702591025301) (lf 90170691190816) (lf 134702591025301) (lf 134702591025301)) (lf 14967087259) (lf 3227993)) (node (node (lf 11879456911) (lf 1035951066443415628) (lf 11879456911) (lf 11879456911)) (node (lf 12685099188) (lf 7969849227131725791292) (lf 12685099188) (lf 12685099188)) (lf 13134604255219359170596) (lf 15435874309)) (node (node (lf 6375612443) (lf 6936651389728249266190) (lf 6375612443) (lf 6375612443)) (lf 5436416071) (lf 8389566517) (lf 8926298196)) (node (node (lf 12416524453) (lf 103364025614356) (lf 12416524453) (lf 12416524453)) (lf 48933972369477) (lf 3260681) (lf 139650460008506))) (node (node (node (lf 598033) (lf 1116988373153185838) (lf 598033) (lf 598033)) (node (lf 12416508055) (lf 120957017227296) (lf 12416508055) (lf 12416508055)) (lf 6510338135) (lf 3359083)) (node (node (lf 10403111059) (lf 1008919574550937678) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 127555966140476) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 8926101548)) (node (node (lf 6375858191) (lf 90169483231246) (lf 6375858191) (lf 6375858191)) (lf 15638077641) (lf 17114783959) (lf 136348368306276)) (node (node (lf 34637904994343) (lf 7969714098252183502870) (lf 34637904994343) (lf 34637904994343)) (lf 103367511432038939215151174) (lf 3227927) (lf 13825441870))) (node (node (node (lf 7379454317793767374980) (lf 1116991671688134708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8120639541) (lf 8191246172719034187814) (lf 8120639541) (lf 8120639541)) (lf 17114587343) (lf 3416479)) (node (node (lf 10256777027746147745798) (lf 12348842040) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1441185969377509408) (lf 120959433146436) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 7449927727) (lf 1035923580733145134)) (node (node (lf 1351717) (lf 7305793436785970806798) (lf 1351717) (lf 1351717)) (lf 100949364644900102929465414) (lf 136905641107641) (lf 15033172012)) (node (node (lf 855780697969049742) (lf 8191210135125922136086) (lf 855780697969049742) (lf 855780697969049742)) (lf 9076770979996205891734) (lf 3391803) (lf 126458870415456)))) (node (node (node (node (lf 1138823) (lf 113254932774956) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 7010609509406131847194) (lf 1482805) (lf 1482805)) (lf 136904298930391) (lf 3244369)) (node (node (lf 927837190347636870) (lf 1035941170838618188) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 104466155454618) (lf 104465953177656) (lf 104466155454618) (lf 104466155454618)) (lf 123709890896033) (lf 622597)) (node (node (lf 12416393365) (lf 8191291194421656813580) (lf 12416393365) (lf 12416393365)) (lf 118211393167559) (lf 2007219) (lf 8322121735)) (node (node (lf 7046766631) (lf 7969714097152671875092) (lf 7046766631) (lf 7046766631)) (lf 15101206735) (lf 14093884496544365527102) (lf 113261777895476))) (node (node (node (lf 1220741) (lf 123153624596524) (lf 1220741) (lf 1220741)) (node (lf 6936804533563976614036) (lf 101165807632416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 122060556353690) (lf 3375457)) (node (node (lf 14026940557) (lf 139646433263692) (lf 14026940557) (lf 14026940557)) (node (lf 1548468) (lf 7969876248729490063420) (lf 1548468) (lf 1548468)) (lf 108203214782563847118798918) (lf 16643981317)) (node (node (lf 4228128783) (lf 8191029986742780477454) (lf 4228128783) (lf 4228128783)) (lf 5973286981) (lf 16645005492) (lf 8322187269)) (node (node (lf 15637881001) (lf 8191291198819703324692) (lf 15637881001) (lf 15637881001)) (lf 48933972254741) (lf 3244301) (lf 15033172044))) (node (node (node (lf 1187975) (lf 927837189072076846) (lf 1187975) (lf 1187975)) (node (lf 12013854871) (lf 8191147092427720228900) (lf 12013854871) (lf 12013854871)) (lf 69825364418639) (lf 3482023)) (node (node (lf 14161240211) (lf 1144031961552699476) (lf 14161240211) (lf 14161240211)) (node (lf 139650796044462) (lf 8191291221909447508030) (lf 139650796044462) (lf 139650796044462)) (lf 15638257833) (lf 6711246855)) (node (node (lf 1318945) (lf 8117360104038119899150) (lf 1318945) (lf 1318945)) (lf 44535388921925) (lf 2023639) (lf 139647037456484)) (node (node (lf 34637770711055) (lf 8117315072439892623382) (lf 34637770711055) (lf 34637770711055)) (lf 122610110881991) (lf 3227943) (lf 819284))) (node (node (node (lf 10403029131) (lf 102260219150394) (lf 10403029131) (lf 10403029131)) (node (lf 12416622745) (lf 103365904662576) (lf 12416622745) (lf 12416622745)) (lf 53332690018337) (lf 3539325)) (node (node (lf 1253401) (lf 82472767504396) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 8191327255104513048646) (lf 14161584323) (lf 14161584323)) (lf 1908945) (lf 98964972666932)) (node (node (lf 92370051022980) (lf 8117459183229922230286) (lf 92370051022980) (lf 92370051022980)) (lf 122609573945543) (lf 1121531563521802424) (lf 1015852)) (node (node (lf 3288719401) (lf 8191246163922941165590) (lf 3288719401) (lf 3288719401)) (lf 53332287348821) (lf 3375425) (lf 15435874404)))) (node (node (node (node (lf 1335435) (lf 136347495530540) (lf 1335435) (lf 1335435)) (node (lf 31339638464533) (lf 104463939911706) (lf 31339638464533) (lf 31339638464533)) (lf 136904298930377) (lf 3391829)) (node (node (lf 5435957263) (lf 123151745450060) (lf 5435957263) (lf 5435957263)) (node (lf 8389107771) (lf 108863999754296) (lf 8389107771) (lf 8389107771)) (lf 1013431976714764448) (lf 13825064967)) (node (node (lf 14564139161) (lf 120955675049996) (lf 14564139161) (lf 14564139161)) (lf 127008023044291) (lf 135256306499762) (lf 963883579015348302)) (node (node (lf 3825606697) (lf 96766955749396) (lf 3825606697) (lf 3825606697)) (lf 1008921229322158224) (lf 140204243140798) (lf 139650057355316))) (node (node (node (lf 188423) (lf 837765193303277614) (lf 188423) (lf 188423)) (node (lf 9002857884217955877012) (lf 7969849211738563002400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810525) (lf 3375461)) (node (node (lf 1204243) (lf 1117005965339295822) (lf 1204243) (lf 1204243)) (node (lf 8523341883) (lf 8191246184813662093372) (lf 8523341883) (lf 8523341883)) (lf 135805324288199) (lf 1015815)) (node (node (lf 4228079639) (lf 7305604285601620901902) (lf 4228079639) (lf 4228079639)) (lf 13490512069) (lf 8523800679) (lf 117656670470230)) (node (node (lf 24741897609229) (lf 5903651740395191353366) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726246480931749908) (lf 3244303) (lf 1015884))) (node (node (node (lf 1384581) (lf 963865986091106350) (lf 1384581) (lf 1384581)) (node (lf 855785096216887446) (lf 103365099356196) (lf 855785096216887446) (lf 855785096216887446)) (lf 15101321431) (lf 3375481)) (node (node (lf 83418980840614172431630340) (lf 1008923972597448790) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228259873) (lf 122058542137406) (lf 4228259873) (lf 4228259873)) (lf 909411) (lf 139646903238700)) (node (node (lf 15033704600) (lf 101164599672846) (lf 15033704600) (lf 15033704600)) (lf 51132458639373) (lf 13872496543863466164280) (lf 139646903238780)) (node (node (lf 91277957943849737030778894) (lf 96767089967126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 135804250415255) (lf 3359023) (lf 17046683732))) (node (node (node (lf 9887797121270329483268) (lf 102262903504954) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 136901614280873) (lf 8191246178216592326704) (lf 136901614280873) (lf 136901614280873)) (lf 53332555735073) (lf 3441023)) (node (node (lf 5972893719) (lf 90169349013516) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 8191345275000580702288) (lf 55531042086981) (lf 55531042086981)) (lf 15570960560) (lf 98964972994612)) (node (node (lf 1368103) (lf 8191327224318187470862) (lf 1368103) (lf 1368103)) (lf 122059751022790) (lf 1040507) (lf 11677564974)) (node (node (lf 97318457376912) (lf 8560289131788860375062) (lf 97318457376912) (lf 97318457376912)) (lf 53332287332425) (lf 3178821) (lf 136354877866086))))) (node (node (node (node (node (lf 548871) (lf 17046683772) (lf 548871) (lf 548871)) (node (lf 12550840499) (lf 87971265249306) (lf 12550840499) (lf 12550840499)) (lf 66526963769417) (lf 3162439)) (node (node (lf 5301739535) (lf 963872583160873018) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 120958090969136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123710025212113) (lf 360453)) (node (node (lf 5972959257) (lf 8191201122429109239820) (lf 5972959257) (lf 5972959257)) (node (lf 13222035588) (lf 122060555403356) (lf 13222035588) (lf 13222035588)) (lf 974931) (lf 102263507877946)) (node (node (lf 11745419427) (lf 5903633724897170210836) (lf 11745419427) (lf 11745419427)) (lf 53331750412365) (lf 1711436586065559612) (lf 11677761582))) (node (node (node (lf 7158066364012550996100) (lf 113258019799084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447573) (lf 122056126218266) (lf 103916265447573) (lf 103916265447573)) (lf 1117012018962432152) (lf 3424599)) (node (node (lf 5436219409) (lf 1117010363385823308) (lf 5436219409) (lf 5436219409)) (node (lf 8389107765) (lf 127555697705016) (lf 8389107765) (lf 8389107765)) (lf 843875) (lf 14362402902)) (node (node (lf 2214813719) (lf 5682272792713718054926) (lf 2214813719) (lf 2214813719)) (lf 8486466157489772093574) (lf 8121131061) (lf 1144027564110495822)) (node (node (lf 12416524455) (lf 7231970434992514236436) (lf 12416524455) (lf 12416524455)) (lf 14430134419) (lf 3178761) (lf 126456320278586))) (node (node (node (lf 1368199) (lf 963865983540887598) (lf 1368199) (lf 1368199)) (node (lf 12819308711) (lf 114359947362336) (lf 12819308711) (lf 12819308711)) (lf 1835229) (lf 3359079)) (node (node (lf 10403094675) (lf 963883578277150798) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 118759872987196) (lf 69823216705583) (lf 69823216705583)) (lf 1908841) (lf 17046757502)) (node (node (lf 4228046863) (lf 7305631307199385174030) (lf 4228046863) (lf 4228046863)) (lf 14564270277) (lf 16712130775) (lf 1035951068523839584)) (node (node (lf 11068316686594672508964) (lf 84672461881366) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 52232775720983) (lf 3293461) (lf 13825245262))) (node (node (node (lf 1384601) (lf 8264979113515059462196) (lf 1384601) (lf 1384601)) (node (lf 1107989973884518550) (lf 8191201136722760400934) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 140202833862863) (lf 3219847)) (node (node (lf 98966046916740) (lf 123153624629344) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441185969646010416) (lf 114362363281476) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 13355992208999971373098) (lf 95666437783598)) (node (node (lf 2617548835) (lf 8117423154432903200782) (lf 2617548835) (lf 2617548835)) (lf 44535523106831) (lf 136905775325369) (lf 13825065004)) (node (node (lf 104465417232550) (lf 7969840199041750106134) (lf 104465417232550) (lf 104465417232550)) (lf 9076798002144061571270) (lf 3309873) (lf 14362312790)))) (node (node (node (node (lf 548883) (lf 95665833492524) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 8117360110635189665818) (lf 1466531) (lf 1466531)) (lf 103972048137830297584074776) (lf 3457359)) (node (node (lf 927820697673220230) (lf 9371954898024021098554) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 104466222637234) (lf 8191201146618365050936) (lf 104466222637234) (lf 104466222637234)) (lf 123710025113761) (lf 12080685108)) (node (node (lf 12416393367) (lf 107761535320076) (lf 12416393367) (lf 12416393367)) (lf 98530627489893313900199942) (lf 111830139851395718072385586) (lf 136348368306252)) (node (node (lf 2751782949) (lf 6051252713483388846100) (lf 2751782949) (lf 2751782949)) (lf 12396644407632502259728) (lf 14093884496544902529118) (lf 139649654702126))) (node (node (node (lf 303109) (lf 117656066375724) (lf 303109) (lf 303109)) (node (lf 134702859460773) (lf 96767761055776) (lf 134702859460773) (lf 134702859460773)) (lf 14832787611) (lf 3277145)) (node (node (lf 14026940559) (lf 123153624596556) (lf 14026940559) (lf 14026940559)) (node (lf 12685099188) (lf 8117423179721670639676) (lf 12685099188) (lf 12685099188)) (lf 13134604253569890156580) (lf 15436128358)) (node (node (lf 2214780943) (lf 7010438366023221690382) (lf 2214780943) (lf 2214780943)) (lf 5973286983) (lf 7852564565) (lf 126452763508820)) (node (node (lf 15637749925) (lf 104463537258516) (lf 15637749925) (lf 15637749925)) (lf 48933972369429) (lf 3293449) (lf 13825065036))) (node (node (node (lf 598041) (lf 95665833738286) (lf 598041) (lf 598041)) (node (lf 16577405095) (lf 122056528871456) (lf 16577405095) (lf 16577405095)) (lf 69825498701903) (lf 3391851)) (node (node (lf 12013723795) (lf 1035941172315209806) (lf 12013723795) (lf 12013723795)) (node (lf 17114325179) (lf 8191237178713918963774) (lf 17114325179) (lf 17114325179)) (lf 66527500738633) (lf 5100634119)) (node (node (lf 10551960982613844508694) (lf 8117315068041846112270) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 15638143177) (lf 2089207) (lf 136347495727111)) (node (node (lf 26941189316623) (lf 8191075027137100775446) (lf 26941189316623) (lf 26941189316623)) (lf 103367511432038939215151126) (lf 3359007) (lf 139651802185806))) (node (node (node (lf 1006739467) (lf 8265105214304626065460) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 8191291208715307974694) (lf 8120639529) (lf 8120639529)) (lf 1144037465621446862) (lf 3441021)) (node (node (lf 14429659287) (lf 78074720927756) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 122058944790596) (lf 1597507) (lf 1597507)) (lf 8523735119) (lf 1116988374025961518)) (node (node (lf 55528894308389) (lf 7674728318260832927758) (lf 55528894308389) (lf 55528894308389)) (lf 100949364581849158054887438) (lf 136904835801273) (lf 819244)) (node (node (lf 104465350049934) (lf 104463671476246) (lf 104465350049934) (lf 104465350049934)) (lf 9076798002144061472918) (lf 3440955) (lf 136354475212896)))) (node (node (node (node (lf 1204359) (lf 5637767212) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 8191201130125690634266) (lf 29140480991253) (lf 29140480991253)) (lf 123709622509721) (lf 3260753)) (node (node (lf 1187857) (lf 113258019799116) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 7969876246530466807864) (lf 1548349) (lf 1548349)) (lf 123709622460577) (lf 1105996)) (node (node (lf 14563877013) (lf 114358605185036) (lf 14563877013) (lf 14563877013)) (lf 127008023060679) (lf 2023635) (lf 139646903238732)) (node (node (lf 3288670245) (lf 87970862596116) (lf 3288670245) (lf 3288670245)) (lf 123709085573265) (lf 115457101795695841518534718) (lf 117659824472116))) (node (node (node (lf 1351813) (lf 1144037459110920236) (lf 1351813) (lf 1351813)) (node (lf 9002857885867424759972) (lf 7010609512704666730528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14899970202) (lf 3408225)) (node (node (lf 11879587985) (lf 126452159529036) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 8117450201319434911804) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798886) (lf 16644087928)) (node (node (lf 6375612431) (lf 82472901722126) (lf 6375612431) (lf 6375612431)) (lf 5973352521) (lf 8523817079) (lf 8926494804)) (node (node (lf 3154485291) (lf 118757188632596) (lf 3154485291) (lf 3154485291)) (lf 51132995510293) (lf 3260685) (lf 819276))) (node (node (node (lf 1253511) (lf 95665833803822) (lf 1253511) (lf 1253511)) (node (lf 12819161239) (lf 96768029491236) (lf 12819161239) (lf 12819161239)) (lf 6376054863) (lf 3359091)) (node (node (lf 1220629) (lf 126452159529044) (lf 1220629) (lf 1220629)) (node (lf 4228358177) (lf 8191327250706466537534) (lf 4228358177) (lf 4228358177)) (lf 16712016073) (lf 126452763508780)) (node (node (lf 794657) (lf 8191147080333092323342) (lf 794657) (lf 794657)) (lf 51132727140421) (lf 2039929) (lf 1117019160351539302)) (node (node (lf 91276186993368266130636814) (lf 8191102048734865047574) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 135804653084887) (lf 3309863) (lf 15435874388))) (node (node (node (lf 10403045515) (lf 963872580610654266) (lf 10403045515) (lf 10403045515)) (node (lf 16711622837) (lf 8117423173124600873008) (lf 16711622837) (lf 16711622837)) (lf 53332689952801) (lf 3359103)) (node (node (lf 1677910037) (lf 84671790792716) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 122059079008326) (lf 14161600707) (lf 14161600707)) (lf 1908913) (lf 98961684070407)) (node (node (lf 810740302977712260) (lf 8191246159524894654478) (lf 810740302977712260) (lf 810740302977712260)) (lf 114912858267791) (lf 1121531562716496056) (lf 17046683692)) (node (node (lf 11215841098488869093392) (lf 8191291199919214952470) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 66526426882133) (lf 3408193) (lf 16643981412)))) (node (node (node (node (lf 1597579) (lf 8322121772) (lf 1597579) (lf 1597579)) (node (lf 33538661720085) (lf 107762474844186) (lf 33538661720085) (lf 33538661720085)) (lf 136904298930329) (lf 3424597)) (node (node (lf 2214731789) (lf 126450682986572) (lf 2214731789) (lf 2214731789)) (node (lf 33539064504365) (lf 114361557975096) (lf 33539064504365) (lf 33539064504365)) (lf 1013431976714698912) (lf 13825531982)) (node (node (lf 1269787) (lf 122055186694156) (lf 1269787) (lf 1269787)) (lf 127008023109831) (lf 2007157) (lf 1008919575154917454)) (node (node (lf 7046832169) (lf 7231952420594004721684) (lf 7046832169) (lf 7046832169)) (lf 5839167571) (lf 3416479) (lf 113262180548666))) (node (node (node (lf 319495) (lf 8264979110216524578862) (lf 319495) (lf 319495)) (node (lf 9002857885867424645268) (lf 8191210140623480274976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332555767885) (lf 3391845)) (node (node (lf 1543675923) (lf 113258019848270) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 108864268189756) (lf 516143) (lf 516143)) (lf 128108608413863) (lf 1106044)) (node (node (lf 6375563287) (lf 8191048001141289992206) (lf 6375563287) (lf 6375563287)) (lf 14027399367) (lf 8523800663) (lf 1035945570965700694)) (node (node (lf 33538393350181) (lf 6936669408524805292054) (lf 33538393350181) (lf 33538393350181)) (lf 102762974726248130400518164) (lf 3178773) (lf 17046683724))) (node (node (node (lf 1646725) (lf 1008901982364893230) (lf 1646725) (lf 1646725)) (node (lf 1107989974287270054) (lf 122056797306916) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15101321423) (lf 3408249)) (node (node (lf 10182981059645284720644) (lf 9371954913417183887446) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094107697) (lf 7674737355146901635140) (lf 4094107697) (lf 4094107697)) (lf 909387) (lf 810743599364210734)) (node (node (lf 15033704592) (lf 7010609502809062080526) (lf 15033704592) (lf 15033704592)) (lf 12249052440094493458500) (lf 13872496543863466033208) (lf 11677319212)) (node (node (lf 105015240155303) (lf 8191183113528157863958) (lf 105015240155303) (lf 105015240155303)) (lf 122609976631447) (lf 3408175) (lf 123159664394326))) (node (node (node (lf 79174300680324) (lf 9150512904345811009594) (lf 79174300680324) (lf 79174300680324)) (node (lf 136901614280857) (lf 108863462883376) (lf 136901614280857) (lf 136901614280857)) (lf 53332287299617) (lf 3473791)) (node (node (lf 2214797333) (lf 8191147079233580695564) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 120960238452816) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974965) (lf 102263507484730)) (node (node (lf 10846892702916925472774) (lf 118756785979406) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 122059751022734) (lf 1007675) (lf 113261375242286)) (node (node (lf 1466419) (lf 122055857782806) (lf 1466419) (lf 1466419)) (lf 66526963769429) (lf 3195205) (lf 15436054630))))))
set_option maxRecDepth 524288 in
private def p19306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e01d808a830300fc0c0417f807e05fa06fc02d01bd0c0e0188302830700fc0c140db805a036a188c04106210c3e020830e8627010418945938afa164a30ec66d0c3918ee336863e8c6719e432346258cf218922e7c6790b9d180e32986028b6f194c2db46178ca6185a300c65b0c01175632d85d48b9b196c2e645c38cb6170a305c65b0c15188e31d86228ba318ec2e844e78caa139a318c6630cc117a633185e88c3f198c30f46058cc619022f9c5f30c0918662f986308bff17cc30c45e78c66179a2ebc6330bad174e31985d28b63199c2ff40538b62014a2d7c5af00a516a62d480528b4f169c0294b718afa2dc2142c57f05090a1e2bf82868b0315ec2c045878af6161a58bc57b162d165e2be8596895b129425644af894a12ba5c1c04317052d760248b98968701145a14b3f89de2d720d1c1a3167d038601a80e08317011c0c5432580920c92191c04906450c860248320864f01241934175806e05d2073c03501cd038e01a80e28123010c048409580860252599c035166503ce02280f28127010c049408d80860232047c043011d0206019808081cb00d407240e9806a03a20bdc03702f505de01b817682f300dc0bc430780720c1a182c03906090c2601c8308964715ec5914b1580722c5247ec1c3037e23f25f5c32d17752fa602980d90b8216a21d3ca8b150a156453842f7864a0bdc28e43a5874a0e9c0134be794762b0423f8ac6961f28ec54882e514e912de27484b68c2315f427783710b2e2c3c30841eb859a07aa5f2c18917a92f8e0b881c697c3151c2698b8a8af315e45efc04907d12f7655282e5149d26ce13d89b28af3151c1f483eb05ee0c8a2bbc5770a2215e25dacad509450be61a0834705f12b5620e8bb4936b04440878574936709e40364923936a248c1b389b295a725a456a836715a519de0ab87f08cd72c4431e46378c6e19aa2f5c57b0ced16962d285ea97b714a42c1c57b0b05166e2a1859a8bb719542ed4bd994ba26b410e8a9097af12340b04381872a0e022c2c57b0b092c7e0dd8b1e97ab134c2a284c2969f0b3c2cd46778b062d3c33b460f8caa183a5e9c2c1057a1b825e8c2c316d52f3e0ab8a3a979b19d45e5c5a305cd2dae2bd8b6b0b052f1e2998bc69793118c2504bc7806a00dc102827704752ebe5d7805280fb014c5d7807c978b0b340f74bc380b201740fe4aa7954e29642548a9a97832aa42fa4bbf8a8e10542b846438caa190a5dec4e9096916ae32d85ab00a52eee1c787558eaa014a5dcc6410cc619ba5dbc10f00d9199631485cb8cca172a5dac41f00d92e9e08c8ba6976718ac2e0c6670b812ec619a8410975f16cc2d44bad883e2eae1cd806c8cb3011402382668a1f198c32c850e8c5b196c31645b38cce16ca5d4c11b174f02dc0364ba5817201b25d1c4110b5b014c2d6862e8eab1d542d54ba18c5a1d5632d86148ea71d4c3aa806c973f02bc0364b9d823a01b25cdc1b905460a225ccc3a305ee0c825cbc26704be033408780f2972b0aa42c34b938a96166a313c6630c4d2e4605d806c8c9719543254b8f89e602245c6c1f303b52e2e18f84c08cef19dc2f585918afa1644284828497132aa433446378cda18da5aac4a716a92e1e29e84e90b1d2e160c481e8970702b40474b81861a12d25bfc2a916fb07cc1754651869201b22ecc5ad00a512fe25f84da8b4b16942ec44e78ca2139a5bdc54d0b312de62bd853f0b252dde21a851b0529167e2cf866a8b2b15f42ca4b7580ca01a40ad4b73863e057a5b8c4ef0b2918e62bd82a903e6161c17585a18cd619b42fb44258b4218e2210c42100d210925b7c55507e117765a785dc87df0b3c2ce43e987de145c1f44b6d8afa16045b5cb5716d315f429e84e90b2112ee25384ba96cf0c7c2a884c490db14ac436458b8a56162a5b2c2d30b3519362d2864d09cd2d8e27386690cf219325b0c6490cf92d7e106829496bb14fc22a858e96b719c4306c6550c192d662be859096af2d3c33b4b4d8afa2d32324c6630c912d5618684ba969b06dc16081f303b3165c5a681d896a70e7c1e64b51874610ca2c7c57d0b1d2d3e33c86688bc719542f14b4d8bc6195433f4b4b812a024c00d806101e516b632985ac9693084428e80d104c108fe01b81a302d205da11ac2350a2a08fa5a3c3a30869032606580c90a392d16103828e968715540794b41840a09821ebc0350a6603a20afc55302bd0f461e883d70a392cfe0b481748003003400083b705fd069e02381a700d90386063811501c12cf608c8158967701241a1806c9673031c11580e0966f0a2c0924b358162056203fc03300fd195e08c81608c0f199430345898b1219a42d285eb0cae0a14271850e966703140734b3188be10ca554c6790bd50eae1d5843a920b2aa4482835915552cbe1c38482965b15f416384f1037616545908288963712942988b1a9657081c11e45fb8aaa14722d1c5a30bf52ca6106851c8c6b2c4431a4b27874611a42194b25874611a421d4b238a5a0aac2c14b218cf617b633685ec963f08041424b1d841a0a3a58dc171095d2c661d1843a8c9f15f427881b70b22139c33d866d0c9d2c5e29085828a4f149c136855e962b0bcc19e8304962717d4588c6790ced2c3e2d08680961b10fc1dc43ab87520eac013415f831213120aec15d00c2057a585c54f0b39) (ReplayFast.packedGroup 6 0x2d3c3c782211a5e1e2a3afc67b0b3e1d7a5f6c4ef18310886110820717da1e0c29983d118a91d7e681878c84431de45a7878f17da1e0c673878b0f0e1d7c3c681710a8e11246768b23055619c433786690c8617a458884ad170e131c3c48be109821dfc1ea84ef0aee349c13485090441339e5f6878319ce11743c24c7d99da31f2673cb4f0f1e14dc1368d2f0cfa18c46738cfe9a5f11246954d2d962234ae1618c609a0f2f846834d298a920982693cc130b1d342664e878097db2fb4684846108be1e3c277877e9a132fb43c6844919da11843c7853f0b1e340633d859f1a0119b6253866c97db2d3c3c7853f08921e345f68d090cd12fb63c28ced17da1df2692c10d01e5348e28d84310529348625a855b06160fcc1f34d1f88d6167268ec3a30bf5346e18f855107cd346659f85fb0f05345e2a48b289a2b34343c04d1388b61dfa688c6691622343e1618b589a1b1e34222877c9a17157c32e8d09962230a2683cc790efd301e5778c071609341622e8b469a0733b4680cc1b0ebd33fe676855e8c7718ec2ad4c018ab6300425a43af8bd218c42878223075e157a67ec54f0b3133ee2ac83b888cf119c60e4cf988ce2e5267bcc1f060a0bcc1f34cf588c21662679c1af02f533c61a4830899df0c3459f84550cfe183c1b64c6b82ae31aa5e0cbc105cd33b63c3852f0f0133ae0dc828499d3154c28e4ce787fe1e02672c519046d338e22e83e68c7718ec32f4ce196222d6266fc0eb168133762a482771681336e29682a10b053366220852b0b01335e16c8adc99ab02e424b815a99a715a42b1851c819f0344067851c99a302ac0ac4caf822232ba06ec0bf01b932ee19582f101b632ec17f4ccf8226038a666c00300f5332e01580a30b4d332604f802b007a02fc663c5a9198b170406d4651823202ac3284cc384560392660c041007a27d22f3c5af0bce07da65fc47f160932f617f85f30b750c9e1a18326997717cc2e44cb988e2057265bc3a307cd32d606280e29967081464f42658aa6062426140fb833200bc01e80fb0bb10976132851904b9174e08180bf079203b22e3c0d30a3916e605f80da82e7081428e404f809e013402881730ba6171c2dc8cb181b2002403c4caf87b603ca656c0c701c532ae12882450a3932a612a851c994f319406d4ca58182036a651c37507c60c82650c07500fd16461798304811701bc045407380e602a4047450b96222aa42c845058a0a142c5ac8b2196420a1264fc54904bd327629584410b09326e05b86568ca300e43284c9987460faa64bc8130552223264ac5090509324e1258247098532462a984c4991f13c40dd85ea991b0ecc06d4c8b80e632260f1808c990f14ac2c14c858a7a2da45b0866083b706ec0ed4c8380e60232640c299054a1d8a63fc1e3015a07f263ec2a70b0917ee10685fa98f7045c0744c63841a318a63cc2c316e131de16f8a3498eb02c40404c738156024a638c0a9010131be15f8089128931b615f8b8e98d710942404c6983361762633c5210b090fd61fa848098cb16dc2e2428784020a641434c63859a0a5262fc5d918bd1996332840c98c314dc2c94c5f8c5e1032624c5491891317606680f298b70afc31c4c59857e06dc61e4bf584ee2fd262bc6810ce6164c27f8580969f153c5a74c498a66312262ac5491891314e29b8c4683b313c40ec4b8b8aa22e2a298c1710a6212b2628c2cb0b25312e1658c4a989f14242cb4c4d8542198a625c4f10b292fd61028bf496cb153c5b2420f841e062a624c2770ae912be17e84ae988f16045ab8592988b187433d4c3f8a5a30fa621c3f7079d31061fb83b8987f0aac2c24c3d811213cc0ed4c3b8a422fb261cc06300ce056a61bc11b085201940b04c3583e60b9a619c2070471300e1cf8c02986317042d44c2f853606e41444c2d873e0ee231ac5930c6a1202615c2070a391d5629583f50b0a18dc240438d8eaa0e32614c2c30b25309e2948580984b0f9c248837c984704640364c21863e0df260fc2f5060930762a5859898370aa42c14c1996ae163a312c60b0c2918860ae8a408c370bf4297839f0772188430d86430c4a12ac1e68c17898e0c2c2604c1587e6156a609cb570b05188e311867298230bcc1904c0f824e0f3a606c58317120a1a605c08912b90fa609389ee862b01a41d18b19062a104c1f383e9181303345a14c07876a26ea602c2ff0be6014a601c3f707993006319865c97ff01dc0464bfd8b3e197a5fdc11d084d2fe629184c90ab92fde03b8094969b13245cc4b09969a2c22586c2fd07ea0e7c2978b0c97eb14cc11c4bf381da172c2d34bf180ee023a5f7c0cd0249191625583b90c4619125f6c4430b012fae0578092977b02e40ad4bad929604c449b4ba78a4a2e6e1ff855a96a311745a84b9985fa12aa5cbc3fb0ab52e562a18598970302b40494b4d954a15645824b4b87ee156a59cc04117d501f6015807c83b315f40ec45898af6162258fc399175919e632c8b968cdb15045c0466789e22d3225bc4a7096d198e2bf8b1e8cc3129c5de465b83622e9a32ac57f1735194e2bd8b948c8f01145a54641822a2ce231fc075166d12e625384b8851315fc14444ab894a12aa06cc02d01b112d625384b482e700bc0b942ff80620bfa180c031060101e6015807880f700ac03d40ed807a03b206ec02d01b9)) (q (ReplayFast.packedGroup 6 0xa4a256cbdb0cd22aa45888529181a0a2428484e116b1076e29484ac83af14842fb859f0b0506060ed81d709da06026c1c3a9086535a622f837e97c70a940f981b717c50c860af826506860c82675c4f108b602246c185969827304c5ac4bab87322eaa66dccdb1712313214fc201053e33aa677c3351ad1182e051860a844b0454112475588821d5217bc04905ed2f0614c8bc087cb0cbc1f24c2d8a5630b2664c0f9199114162778cee89bb137428242ff86760bfa5d2c045174934660808d18990702b46414da981fe036a66ac11319a919460da865097f314e45fc4da786f22faa6d2c34d060935460d781768217042c6a84d39891634e2661c115198532ce13b8cb28cdb13ac3364ca3867e328a045c099011512de29e84b68cc314f43304641806a19023bdc2210ef5368e0898cac846700ec1194d918a961672608c33d1821068e01b81a292b704bc099895a8417082c6c84bb382062eca5e0c2b91782198a6d0c2cf0b35077604484f30596116c2cb867f0bc6183c0ee84e506e5367e1a78428973b06c45ce4d9d860a007c03f4d9b835605da1f2c0fd05e20f2418083e5081931e608a8c790191366601e80fd0b55365e057837917e13236060810319190bfe08485590821001e01886010b56001c17f4d95815a2ffa650c0b51941364e0d78175004a34da6c8c209004d363e1bc8d8d815e0e726c5c3ab0242009a5d2c10d174935a66b482fe985b11146164d8986a60d7a6c3c5130a2e15d26c2c11302b1266e22b8089126a25f41e489769333266c1d889989b0735ec0a84d8181562fc26bfccff18ba10e26bec3a308d610ca6bdc5d10d01038e08980e3195a032c21c4af98a2a09823dac7d3088a1ed257ac97d15f20d9c57a45b981ee16e26a1c3e301e5182e6a183650c1535e62ec862f081d171e58a837c81ab03542e34d7786b601bc04c807a82cf059c0bf415b891e056a6bac33f06ee0c826b9c37b00e535c6244815c9adf0d0408d83d5091a108a5d7c07101462ebc6ae4d6d8926056a6b5c377011d33a608d8d30842300840c5821119d135a61f2840a9acf04746a54d65823a15bc1a784269ac702c403f4d6180460bbc07983c1061d357e1a384229abb028c1ac807a9a8f01c403d460b8c2a184c30585b31a8e0cb41874d5b836a01b26acc0ab02c1355e06780f29aab0d8c1c54d5386820c826a8c0c501e5353e12582410a3935360d78b3a9a9706d41404d4986ba0bfc6a3c00d00f5339e0638ce68027004c00b806c9a8b004400a806c845b08b407140c98192038a6a1c32d06ca0e2a65ec00f00120d7465e807a9a830d7403d4d3f80c201942144d3d86960dd41ea832087af185430985c30b660364004807a845b0f5c064422581ca0894116851c844f0e5c56a40e1844e038269dc3d91a6534e61a5811107b2108a69bc3490609331e0168cc69a6b00b40818337198d34ce0888c5c9a6300cc058806c8cc70a6415c86629a5f0bd41834cbb81820edc65d4d198182087406c4d158912056a686c11107b203ca683c02502ed340e0608d0182060ecc5d9c0db1766102a67fc3df01a203ca673c11701c532d61bd832099630dec5f84ca9867a0dec6084c8383c2062c00e809098fb00c419a85d898f308b425f4c559622164a60cc21b0202036252dc0a9190526160858cb492f302c40b14973822a32b24a9c5ab0b5216d42e08cb0929b170406f492580c601841404733821a0562074c11301d1039e06380e68df3006c03f464585fa1912349c37900e51996347869300d916b61a28304897f045407443e18502155c33280ec846700f4119893684ab16b42054233807e254c020897904aa09344ae83e10a661d3c4bf84bf06860cf44c2823312e512fe299803f12a601044bc859112e612fc4c282338ab21be4399894d076a08cc492474f82220f6c37bc341084d0f8601f8953049a257412a804112f22ccc49286f712fe04441ed8341084e2c542b48973047e0f844c246f79666249401f8953049a257402089790dee0ed44b9833d0e9d1bde01f89530dee087411f894c8e9f01042c88978897f06a425f46f98ab212a43a743e58c0618ba1f0c94d043a12a437c425587ca252c086803f12a601044bc825704b609541268b4907c203ca1f2c03f12a6095c126896b05b625721f0c3e107ca1472483cb4319510a3e109828e87df241c52d81c114e50c5e0558bfe84431e346768b4f0f1e0b0c11087830a7e11646808592862b146c21d4221862e1e141f7877f072a088458c812318420dfc18a808d015a018c05584fd1a3a12842b484da87df34543c683ef0f1e30643c48ced0b0219a4588845b170d30661d1855107de1e3c3c687811a1a306428e82070ef231f43348b111a3130661f7878f0f1a30643bc8c7d0cd22c4461dc45b18f130661f7878f09de1e3467685330f16160429b866916222e6e22d858e862f1e0418b87790f1a2e6c1538c9c97370fbc3c7845319da19bc334863116222e1c3c48b9b0f1614dc1ff858f0ab613bc2638b8b0efd2e6e1f7878f08a619a45888b871a0e1e2218bc3ef0f1e114c3c6820717361e2c2a385330f0233643348b11170e1e245f084d30982147418b8b5c97370fbc3c784530f1a2e6c2cf8c3b0ef92e6e29b8ced0cbe19ec2c78b8709de1e243bf8b8b0f02131c5cd43ef844215341f742218ebe) (q (ReplayFast.packedGroup 6 0xfdc22c8b04895b00e401a895a875f187c337858085730e8c235843a81af035c42982b881af035c6db8525103220d440584450b0219a458883af106e0eee29b8dde875f035c173c2cf16390ae606b8db70a4a155c15c853705ce108456383f711ba216c16084f11bed0b9e1738447164d0b9e6db82c3041a30341d789631bee37f215cc0d705ce0ae446f42e79b6e0b3c17382bf0f090b9e0ae8447155e28dc3da86768573035c3f98203859e347a0e4c037006a08f206bcc5501ae21e4101888c81af035c62a82bd0a6e14940e48819106a323c222858116d6304c334883309de2c440af882516f20c7c41641c981ae31542c682bd15660b542928537057a155c0e482b908422b1c1fb88dd095a2dac33888db0c8609942638b9911b10ae62928537057a07241e082b905fa2ae458a8cf106120c1c55f8acd00ca0ca41a28347003e0bbc02084d1099201fc5608ac706222424202860719950ae64738df716d613bc4728b73119107264578c1b1bee19a427884e909de2c4442488ad1126057c18f8b791149071e2358598830311b42ce40d78392035c15d8dee81af07240c08c550a4a155c0e380d7057211142c0866f0cd219d43188aa90b46219c6e682e708423134408886f0bba20ec1fb8639025a2b12173c46b0746223c6e642b9911a20d442f8bc110e1071e0e48c5505aa2aca06bc20518aa155c44582b90842035c6f6888481af155c21080d7105a0fdc2238ac281af17742ab84210a4a035c6f684ac81af06e4338866f0cd219d43188aa90b4630bc142811f0a1a035c6d782e703e6216a06bc61f0bb609a406b85130875035e2928237047205b406b81c7077607cc6e845dd8aae1084292846d158e0fdc2ee88dc85730ae44458c550bc2204c41f88891bc607cc337867511622f2a2f0c54f08d61494418883510be239c17e85e10c0a18c44588b9917f2131c47484c119262c5454645e183e606e42f085ef1b9e30bc466811f164922c613482fd0a4a181430f84af173205b42ac823501ae0efa418c3a30a4a1604338866f0cd219d4321861f0c622aa42d188eb05d222c4418880b17322fe4144812d098e20cc6498a8e91d7190c29288eb1062202c32c81bb0a1a0a12475c3a3116330bc447c11f0875177641681b90bb9222e62a8557087a11146be84211bda23720e4c1810a4a072445884450b0219bc318888b111e36fc23582bb1bd1222e445888f8576223a46fc557084237b446f488b840a0adc2a78dbf089211b423582670576222c4428539073e337a458c2bb11190ae662a8ab28393060462a81c9040711142238ac88393155c4758dbf05a611ac2108de711b9060662a852510f222c445788190372306c33886690cea178c55485a3155a212415c81c903e60a245bf828500e20b9c04f820304de01ec2da81290baa0602556c5571b7e0b4c2358421114a0fdc15d8aac9bff03ac1f54ddf8582138a429c8530ed931660f98c58991f20d4647880a978309b45e04c9787ee2c0a4dcc9b916060ed45764c559bbe325a429c2a90fe117e662a865c89c713c45ac44dd8aa6130a256c8dd183620b21d7c4f110a50a6614e84ac850f0af429b857d04da080414c8287075e138c26e4287853209b415e85ef0bf219f414382e9025a31826fec8cd0112217a429c4ef10a537ee4b18137147537e65638ab9076a26b26fbc2a9182537d61a384289be7293455182e5150d07f60d281fc9be303bc6cf486790ce204a6f7c2bf107d347e2a68d1e9bdb0fdc5634deb88da16626e8c3f710b537361448287107523062358b7a8bbb20b446085dd183531b65658963029227aa460c8c1105a31b442d4c4d84da31346d7885a902320b46e8881090cf20fc43381f31b9937a64428dd110cd379e1fb8aac99bf18c431383f71b5e09a466f83ce9bc303ac6f04de5868a0c226f1c88d184e22226f0c2691681377e14d876c978307cc5e04ddd868e0c2267dc34919ed310e1cf8c42996711143df41c9983607cc0db81c90ce132662ad83b1095519665cc82fd19f50ea62e1861482430b340908c6282d310542a38c98824304840918549041a19645e3853304ee33746598b29130a0ea411d8169004d376e17e8d889bb315142604dd786a6139a6eac4c704c9374e0238049098937461368dae9b9b09b46e6480d9b7e20326e7c2bf1879373615f82e69b97030406c4dc9805a00c41de4dc781aa0492144c2b903760a226e2c3a30a39370e22e8cb6969714945a54daf8a4a36ba620c39f1881097e0c4825e9b83154c0c48262969714ec5a541c98bb607224d1c17d04d2097a1d7c525075d26861a3830492b726844ad89a29b7f0b4c5854dbd85361dd26ddc01f00460492621c53b18852a5e2a884c2924b249459e4a3986a60d824efc0b300fd27260d881fc9287250c4e48149147126864d183b3076e2a5a4cfc2e1125b267c4f481371259267e099812f12c1256e4cf83b1134124ae4ad89df026e24aa18ac315052536e605980809b6f0b3458e4db58f3a0a943bb4db380a617fc1c54db180ca01a40ac4daf8a760fdc2af4aa1822203ca54cc0b702b1268e55089a3076a2a625c1c1e7170607ba672c01f011d182e1ad860a96f30b0c22c8b7886431444672426783120c84133825f0046043c0794dad8312154c132825f098e09a42ae4dab92ba092449b4c0d97ee) (ReplayFast.packedGroup 6 0x18c43248289051e145428884b713462fe216fc2890a6e0b240ee863105be0e341448513051e021416480d703b20af4204811f1116101a204c283165a217422e884f14360bf46dd8307159d101e3e684a50f1a1ef40dd85f085bf0a2429b851f0a2a36b20eec2bd0cfa31820ecc29d057a0a3c14482c90a2214dc630829b0cfe19f43218631079e131c26481d910720b7c26182651b5e13040be880f105e0c2c18f81dd104d0f3e458881e83b314dc26384c91072130c132817d101e06ec0ec438d85120fdc1cf83ce86ab2f6c3348b110ee50b263ed87fd0cf6167c28f8c1b0ed10216443808505920bb622187b08593221c3ed4085859211c455786210512221c557885718961a0c2d18681084a19fc2f18643059613c439a87390a6e0a3c252851f02ae18d42418407081220a40db8b8d03e6193c044808505da156413784ab06aa0e32557c2890a6e147c465c2c3188d221e144853707fe18d443fc43f08821ef2420c30b03b90b2614787fd0592210433d859f17b60a743d048418fb60b263fe867b0b3e19f466c82c9108121ee132885c90830a2414786310a6e2e9c26484c70ffe09943c642c985120a3c3fe867d0c6214dc5d384c90cf6167c66c87ff0a220a243fe867d051e19ec2cf8cd90a6e18c41ff8ba7098e132440681bb03960b2428f855f1062130c260817d03b216343f3831d03e213f416a8cd71a7a2b62406c5370f4e20c426184c104ca221c0be830b10822e2c0ee88808ffb34ac14447a9853a2f6a3b9c2bd0b250a265e0880d05120a3c3b98bdb0cd22c443d4853f089630a23d4c87b0f522f0414782890ee62f6c3348b110a662abc5c3887f04be1ff243fc77311962abc1478bc105122f6c3348b11170e1ea429987a716e630ec43f4aaf8512114c40648cb901a0a242298bc1051e0a243b98bdb0cd22aa458888c48f532f04147880d05121dcc5ed866915522c4429988cb08a61ea2465c45311891ea63d48c4b0441231615e83f4917b114c62548a78a7e1f923b9cbc1055214cc3b9484d96ae1652272c43b091210e20dec4e503791fde3fb87d8901b0a24299880d0fde2f0429987d9088a2f041478c270cd22c44299851f058630ec5bc8b6d0f961f9444987fc901b14cc3dd43f58b2a164c2708c94851314cc4028b990a661fbc29987d9109a0aec5e0829d051e2f6c3348aa90a660fd423582b9023e0a24617880c87eb21345e0829d051e2f6c0ab8673084a11041fa887b8a661f92426c84d10f62e645e085330a261fd445e844119b2055c339842507ea23142238d7c90f72e6429985130fea232a426cb990a661fbc557828f178214cc2208c270ce21834447887b051e2f042208c270ce218344478673084a19a42e78533109a144c288845102ae0fd415f80890902229c0a983f308d637fa426cbc1051e11046138673084a14cc42682d11a3e055c1fa88a6858b0b146398a3c9797136c27e45f18afa13bc1a984e70be219fc6278284978314cc4014b898a2237aa557c5330fb11fde22287ba8feb111c55747c7888a22c45dc85848f0f055c62d428f851e14cc3fb4319853a0a245c48b16851f1f5418c866916220a3c5e085371bbe1e1a18cc7f90a3e306c3b7425f859a36dc114825e851f0a3c5e087c706321fe23e3c265098e14dc28f85150cde19a43188b111b5a2d2c15b8b5909de1f1c5b987e084bf1454288825e851f0a3c3fc8bc10a6e1fd46ef4bc18ff62e6406b8533118210840ab80d707fe2e6e0ae8a4a9733144467a428f8f0e2d9414787fa83af075c174428f85861fe414787f58cf6167c18cc6550f6d0a3e5b487f4845f14541ca837f164a0c6403b80cd024a009c147822f02d52dee635867296e331cc5254621859a0b0c31043cf8a3e14443138631079e37842af41bd837a0d8231ac157058618d25a6c07717dd2cbe1a08324830f061c0f343f5889a0fd2593c15708a22cba58ec44d0ea92abe2368432955b031c03b81248c6f14a42c0863709052a5622d8b70951f0d346ad4a8d930604bc4ff48eb8a6e163a474cb570ca9239e16187ac91cb2a144ce83b514f5237e5218a4b076a265a46ec2dd1529236e0ed8bb9184d236605f8cc6919b0a746de48c9872a35a243cc53f10f112be29784ae897714f425d46558a5619520b4c45d02d122c62978b988ca3010c32843e181fa0f82457c0ff198d166628885988f271e4c222879a915b1f9c22287b2873b37ac1ce436f89d60dba446c88d184d223e17e888e914b0ec44d8488d89922232449c45d07462c9c68d84911841223e1c38d88911b2ff45d3446588ca2dea442c29d100d15462a888849117117c21d488988c61262310c6770c41221618f83f090f313bc22a859690e313c4277885490df2fdc42f4867846a26141f5485f8112116c4b4485b850a2e242c244f3837613ca424c525169901d603a8d62907f154c418483b88b2303a326c1a304b913ce27983530c99177615185dd0b1520de2778b9a896f132425b44bb89d212ea418c53b07ee0e7c3138631079a305c5a542c5858a02244b24819834a320a408c2c519b51ed6055808e8cab11142c0463988d636fa2f7cac7159a156454842038a9a147206bc0d70406155c21084470fe21f7c3da8c968407111c2928203164e1fcc29b87f10f8a1ed42f0c2c308b6311a06bc2b301ad17765c486548a1b)))) (q (q (ReplayFast.packedGroup 6 0x10241f5830b096a12e427584ed02fa2264428822f059a0acc1af425f969619b432f88990b3e097c598435f8512147c28985110ab615741f9826910cd0be629c8d2085330a644584229851e0a242648085100209c411881dd051e0a242638229079e02143e78b8b0fd109c604287dc84df113430d41fd815a07840fe4231810a201a114c44506a60a3c17e80850512144c61383cf0ce219bc321860d0c3e22c442483611bb6223c26380a301ae0d7c1148b15060e0c2417c826e84530a3c257802f051222c426884cf010a0bf410a851f157208a41188a9b1362196413883a10d8a2fa21afc2a90eed09be28884090982238a0eec0850f7e0766288828903b209bc0ec8b99113907661af81d910ea0a240ee851f077e226c29d83fb0576055c14e8b170b3e17dc32f82eb0ab6131c132881703e621121dfc51306be076443a81dd051211ac18ccdbf063221121afc28903ba0764299851306be1124228844d1b7e1ebc2018877108e0c6621d811f06310d7e0ee844105120ffc162cb7b19b1077614485330a2614444508cf501ae060c0ee82d3109e055c162835f08d611b4210889714960224639897e86bf213c3fa889701120d7c69f8c37012625221afca4918e625f2162c449089a11444548403112d077614488a10a22076443e8cf50306035c29985150302347c44b842104ce0aec0ab82c5109d076604281d9169e22ea0ecc1d9010a077414485110f621104137ccf501ad077665988a283b302143df82cf0f620a2414785111b22112468f8c270cde20c43d9408585860d7c14481d9010a144c0ee845301ae147c1df826f166210f45b687b884df0efc1af808508b61164448826f11290efe1af808508b61ebc1af80850892144c22c853308061eca1afc28903b20a3c0ee808508a6116c22c84490a6e14cc28f851305fa111432a86710cde19a4321860d0c3e18c458888b1095e212426784d1005e0efc20282c316b2137c1b0835f01462eec35884030d49101628f82890a6e07740ec828f05fa111432a866f0c3e18c41df86710c8612bc45884d1099e19a4588860d010a114c22d8407005e0d841af80a30d3a2eea1dfc4050abe04041df44b788b61eba203c4df1a1d07662898533010a112422d828f0512077420382c303b211643e687ff08061f9a203c0850892144c22d84590a66225c4548403116e0b0c13741d983b22da2201c893171615446f88d1a84df02142248289051e132429b851f0a26144413743cf87ee0e3617e86550c4630b2164c4c918010a665dc865484bf10f461341dd84be07743e9425f88a602120eec29904be0a3c0ee82890a6e144c598843d184e19a45888ddf0f01097e12f8299810a116c3e0425f83ba0b0c14785131116097c08f829884df32145b4830b0cfa0f9c3188c1484bf077416180850892147c2898b31087a2db41ca87d71842097c22c888283bb0a240428449051e144c288845908b60b0c46988bf1662224c46b84c9190a0c2c61241d98cd621220c1c3ff01ad02163fe840303b20a24164828f0a3e19fc33e86430c3e18c41c68085030622dc2648b4b1151060e17e884918822382042c38d0cfe190c14480850592035c0c181d9051e1174137884903ba0b0c43082cd15b909be0c181d9116e077413782cd109d0e3614480850592035c33f86430a220a3c1c682fd1162131c2608b15079e117457743cf8a220a24164867d106207640ee887a871b060c0ec81dd04be213a0c1c1d903060a241648537051e1444161887d071a164a0eec67d03b20a2404282c901ae14dc1478511080e0f3c26384c9107220c4417889303ba209a1e7c67f0c860f3a203c289059613c40ec80850592035c0db867f0bc607cc5c68c3d010623243e64403887a076414480850592035c29b8403080e2e1c2c784ef0a2612dc12f8b31119d12de5988870880f19f4318843d03b20a2404282c901ae144416184070ffe20c45a887e6880f0a2429b828f0a3e13246428b4b0ab60c2c3f383f30811100e0ec818310fa07640c1828f05120b2421e808501ae14dc28985111662220441b838d8cfe19f432188491162131c40643558a6e13245c3867f0cfa19ec32186310b3e0b7e64c8c2683b30b240ec8289051e14dc28f84c9170e09bc33f867d056e190c3188c99188d076616182890592076429b851f188e11143dc426f970e101c33e41dd952e13040be884083b30a241478183059214dc28f81d904be099426381dd188e164c33f867d0c8618c464c41dd8b1a239a0ecc2890592147c0ec82210a6e13c41608df7188e11143b241d98512060c16485370a3e07641618c47088a20f20ecc58d05aa0a240c180850592035c29b851f0a260b046ef8c470cfa10f4222838d166221dc439845d10de34120c1c2890a6e0a3c0ec8355051214dc164808501ae0774313858d05060b7c16a84b702be0c2c6018605051e099426388b10312072c318851f0a2a15742ad826904de09c42018dc1115203bc1f187130e2a1c4402484b109aa2eac59d80970b5e16ac2eb861503060e4453744b78ffe0a24164808501ae0774318851f0a6e0a3c264855b07e6192427484b516961814424830b11521026289851119c50b7e14480850592035c0ec81dd0c0a0af429b828f05be0e3420388e108ba2ac445b822905fa22c45498acf0ab20c241a38ad6880f) (ReplayFast.packedGroup 6 0x7fe38d86fd0e6e017402d805900be004c29b874b0cd22c442c982b70cde18c433886430dae14841aa84a50afa12ac2ae855b04d20eb41d8850f03fe36b40e387588e971bf414c87370a42160c14b8db70392205a36bc2990e361bf439b852100b6016402e805f183619a45888013170e318426082b7057a1c0c3a586790e410a6636886fd0e6e1b4c3668299098e132413286d68e6f016c02c805d00be004c38d86fd0e6214ac36c8c1b0cd22c441548b870eae1c3c3a68dd50f8d1bf638d875b0e6e207c38382870daa1bf240fc71b0eb61cdc02d80590072017402f881f0dfa081c00982cd038e09a4418882f05862b42418c035058626ba417c5370a4a0ed4685481f842a152a34dc5230e3614dc2ae8bf9098e1a6a40bcb230b060a8c37947598eb21b5c37d817111b519e6631820d16e606242a98678901f070c52a480d828604ec4e747fd929204fc49447439296274409d8a068e5f0aec4668a368e4f055c51a471d9452087c518471b96ca1b0a385c30d16a51b5615981c88d370994397464584d209b437a8205038d137e29786448027137c03680130daa116c34d46cf8aaa02141028dc48027137c03684491b7e1b3c00986c28d9f137c03684491b7e1b0c22c86a28027137c03686bb09be01b436780131a8a2dcc59281251b6e0a5c2958bd10d5d1b562248dbf0d851b3e26f806d089236fc367873b08b61c6a367c4491b7e137c03686cf1a8a004c39d84590e522dcc39781250e6e36dc14b86d50e6214845e846d5978e1bd42968bd08d9f1cec22c845b0e522c9438d41c9810a08140e444df889236fc021804909be1b3c1c187268d9f11246df86cf09bf1b5426f845908b61c7226fc049008a112426f46d58092010c22483828d9f0124022844908ae137c3a1459199821ff42c889f7007e275c0d189d3101a23cc1ac86cf0e16070425489db09ee27f22c8c03f13ae068c4e9880d11e6330419f84f909ea16444ed89fd13e2070425486d4901b00ec63889348ffb2c544f847f585860aec42147ef98f6021406440d781ae1f4a3d4c1570ea90dae1b58ae506ce2b8a1b5c36b06d22b7a3d0c1131a291dce178830e8e7331946a34735865a1762319c0ad0c651cae2d485b31a8d1c660608cc68e2b18541c847138fa21f5c18687c08e230cdc1c58ba108151b161e482548d6301540b140798b6e01e2352c0b902b11a7607b88d88d0704340b043bd873e0ef232fc0b10cbd19ae2948b6a8cbf046c0ac465d821a317232cc04500920fb2327c01b199d18ee2058183081d18e603880a100f118de24584328c6b0d8c187463383c62ffa311c0ab1679188601f81950b51186e05f8be88c0b019c0ac45f5815636122f8c7dd100e11043f945eb879235e22d2c1191531062e0d4818a8b43181c187459d8886161a2cccbcd17b5002607f809f0b56176403e85b50b8a1f1c03c80091b5115fe1a58bab085115661a58b9e89772e1c5b084ba81af035c3f7454d949a2c0c23f8afe8a970ad46db453981ae1caa299c47d08f62bea281c54319e913ce26b84d900d913b64c089fb025e293226fc3a316dd133e2a683f187460fc2261c3530a09130627788ea8973152c6e944b586820d2c1be440789a63762202c0371a99100e0db8b8c87e3011402483f087ff0b2c67543bf878a0f244ff43a185c60b745594387821e31721afcab713560ed456143198cc616945f1426789e2099a16fc12912d10b26100852d10b50b1629f84590b2d0a3e281858283bb15040ee4289894a2d8c5ed426f83720a8c15e82678bd6099c2818b2084cf2d6427f85ea84bf13c45bf82310bea13fc670422993d604bc4b141dd89d62d520ecc8850f59071e0428037006a08ea042c267010a14446f5828903ba071c1fb853b051e147c0ec826f071a225412f822884df233c44b84c90c7621220ecc28903ba071c1fb853b010a0a3c28881d919ea035c21f826e84cf0a3c14481dd038e0fdc133851f071a0b2404281d90f71099e1af826684e326a41db8ab484cf19dc0e3828903ba14cc1e0842107ee2e6a117c95d13c204bc51a41c7851207740e3822986be035a0e3c1dd010a0a24299851108e20ffc0e3822f08420b7c133885d0302055c15f88c7147a0224639822884cf0214288859d08920a240ee83ff08820b12117cd1f010908a64b28c371289071e0e3828903ba33641ff8673084a11040ab84810892166404241c7810a0b4c0e38363051207741ff8471010a14cc460842110ba055c0448b7112fe30dc4a541c7810a14446f581c7118d077614787db04e21ea40ee83a10f81077633984250cde18c4334827105121f6c1df828f010a129428f851304ce0e1c114831903ba227c23584c9045e226a1c3c451108a055c1c3426785121f6c1df83a1010a0a3c28f85150a220b4c31c82670806226c44f83fb0591100e2218b26870f110c1c38636877f0d7c3e943a1971202121afcb99010909c613887a085bf2d9404242c98a760c3427582c884e32d3c0424231983616845bf4085810a09c2117c53b172d08a62bf84f2810b08a4147823105320a3c1188229010a0a2428f81dd117214e412f80d7045e18f432e866905bd097e29c8441111908be3198289010a077445c85390e321c5c14782310452147c289851104be22ac22e8cb3184e19c433786430c62076c2ad816d07e6)) (q (ReplayFast.packedGroup 6 0x2226ec205046d13561ec810a87cf06ac11b43838a8a101c269830b0ae20fcc1e64185830a135426e400997162d9c0d4831f0aa6374c61083e70aa2044400483828cf3150c2ba466591ea24641e489128cc719ec2cf85868c8b1ae432282a90d0d191635c86450d42111434a46458d6a1ae435686a10c8a1a6467c86c10a7a13a4688858a8c8b14ac34a864516b6161232dc66d16c22cfa32bc5471b8519160158031147118fe2e280128ab32bc41ac8910801300242ac457f801215fa279c00909e518e60048baa8bef00245d2420b8012082a2f4c0091b1517560048b9c844f002411343a580120e922dec0091769166e00489b28b33002456a459180122ea22b0c0090cb515760048b1e875700241d541a78012069a2adc0091675009e004802680db0024036453b81fa1b1229ccda30a6b2fd4298c28b0565070648481c114b90ac614582b083bb07745b088788a17105424c44e189c221342c0450980120d2c5c84301975a051c09a89d08593010418042a185420b22144c57b0511138e0868d1489b71494620401381ee004a267c0c1183112b60578d6a89570cac3b9446d85522c5a235c0ad1911119e166867887db11b41c143cf810a30ca1e1c085185508de0428236847b021411e4239810a08e21ddc0850a690eb601e8590873b11ac2674389810a3542112c5130a2208921b8c53f10750dae04f8d4886ab15ec6eb42cb8596217a009c0bf01b1000e1ac80070b6a01ec001800d00250c66042823e8603029439a42f594760b6c54842d99652371a163c9fb02762602155c049008a0e8c2a383ec810f0d4c1c4808706e10a664fa836713ed0a0602b86b08477021411d42618156195a12ec10f19fe32aa111c1c30c71083e0048a8e83b700ac39541d1854e0aa43b041cd85e20cac18041c784da037a0dbc117068e109c2b3830505ea08920b8c0cd0c7d059e00485170ae2361c0da8c2282c30974107826081231484296886c8117045c3f7405f84ee021410681a30475017605c8d8480b707440e78a6a80b325544a781cd12cd00e601c8a4105b228d201cc2e511b900de0178c68806b00240368b9d036615ca019c009008a2eda014c19706d2073c04585bd0baa059a009c03106b20ccc602400980261b540044013838e2d3c36140118a9e33d2004c68f038e1b0c0db801300ba016c140817100121bbc153874d17b619a45548663169e1c12004c2a70a5a017402f826d00222f6c338866f0c8617a43188035098e136c2ae853103b612ac2b085090a7605bc19a8223076a2f6c33a85a3006600a44818c1d17260adc1748cc900122784020868507c62a7201ac01104da00dc01c8aa68023004413682a7006a1d1400986eb00b601640b082bf02ae28cc17485f70bda198c1678702806b09b4153852d0af600d401980370072119452c8a9b11da240c4d2873d0e12085c29d8359162e0d7454f866f154618c42878491090e149c1e18b08802309b400980590022017402f82990dd6136c233809118161c8214cc29904da016c02c81610e4d05c63a881b70eb609b400986f100ba016c14086db002600dc0f981711786294a0dbc1c7002606dc3ae86f10ea2166c36d8319059e1c1a0dbc1c7036e1cec38b81c700ba016c02c805f0ea607fc36e41b78a5a004c2a1859b056e0aac16386eb0e5a1b4c1538445036e16143388deb0bc62e3c39042c78556004c5e182c7079e1b9a163c59b0a8614b402c805f054e0b1c36887c7098e13f4281839c858f0c640ff82cf0e010aae2cd80130d9a1c243718319059e1bfa14fca751202071452b42998a721d22133c36b12de25c41b2896c83930e5422f837c838f071c35d41bb853a0b1c0dd41c7838e004c34641c783921b440e381c90531071e36a81c900261b9c35582c1040e071c1348085006a00dc5958297039216640f986d0837706ec13342998dea13c429682ab0582306c6098669053e14fc58882990e510a7e00986f5164619a4588873107761b9a0e4c35503922f1c1d686710cd2176c554801317a612b437086df053e1b22256c01317a613c425681bb053a142a256c7030de62f8c36541c98d6e12b427181c8895b156c25682a7053a1bca2adc0130dc20a1c36f44e380260a5c34684ad8a6e004c5e9852b09e2304a1aac355041a004c25681c9038e0a5c13483ad0cd219d458885a309c61bbc36c82c11869138e29b80131bbe156c61d86e4895b12b416083ad0ce219a43218b1109c62da429b8757187614fc392874117161c3c26388b10e9912b602e805b0502004c37786df0a6e09b4153855b0dca30ec33e867b0c62167c293858b07e610f4256455b8a6e14ac00986e30caa19bc318855d1b5e131c3748b8b17a21bb21aac013178e0eb43348b1106aa1bac36f86e3079f07fc36443ad8caa14ac60d86cc86ab0a646ef853f0d450a6614c853d1bbd0a66008801300b20234625845308b60a643a388c90e450a665ea84d317c21c7c0b48415049a15da0ffc2fd088a0a62009c1ff178e1a241aa86bb03fe2f9402e805b00b2017c009871b164619a45888b870d5d0d5602d805900ba017c3324299987e2ee458d4265807a1a720ffc1ff0dae1cdc3a5866f0c62191434d41ff8dae0a6438d86fd0e6e148402d805900ba017c009874b06aa19c432181ff098e099438682fd079e2c6c39f86cf0df5) (q (ReplayFast.packedGroup 6 0x1d6e19c8390899f047c26745f98bf22dda391c48b0e451aae01686aa838f03fc0e341678a26059a29dc32f0a751d661ab83908bab02ec1a585d48eaf25cc2ba472d8586153220dc33708351a8e39686a28ea7092434643a1874204d409589408ea32b24563847915811d36108890681cf039c58c4731872a126235ac109020226a20bfc6b502fe1cc407e898688370cbc19a8ade8833106c20c806c8e970cdc12a47498842292a3a3cac5079227a2385cb130e8d0f2e2a0870a878b0f141e589e68e8f0b045be4745814636ca3a1c24903e11d0660f843a8e7f13045ab8c668e7b2af455d83c713c9146628c857485eb2b1c4f583c71595084e17a8ab282d7084c0b5473b841a34a239cc08504721cde28c85728e6b144c28b85728e631ad40bf89948e5b064c0ce8a628bf3348c21c447788ee1cb2267c4cf0e5604f449a447788ee17e2396c47714951c6638c8a4e8447088c54444cf82821caa111c91f13762b2c55284cf18ca088a395c969143604ec4f6418b89a6062a394c54902e51c9e07e810302122622256c4ad003e35d2392ca7312c2073c53342df8e4a04ac16f4725943604d449f471d8ad6159428e45f9949e11cc52343b193be00746cd43a1940e252c0a08a4085af0e8453a82d714f10d7e56e813113fd09c6138835e843733c42bb4219843608644cc427184e20ec41d989a680d70c24183806b1a0d17b61db89b6829f35ec0a745118a222be20b0c54902c105ce04281728abf36dc110454d8a42314a170c2e105ae17e42af45338a661532176c2ed0fe2214c38e87f2837319ec2f6859f03711c763ef87d316f22d5c64342ed85da2b242a68a4d05c613e4543427f84fe1c72176c87f05da1f6a299c533149611e4523434f869e2f2a391c34b1b1d0d3e1a7834b09f91c860fc81fb00d912060ab82c308a6120238fc59f0ca512062208481084a315a38ec27d00d907fe3bb879d0f7e07fc3fd4035808600d238dc981149a04d456d471982562b72378c14312891bb60a5814d126d0cae19586ed027a050449b46ed9282051c4e3432b92d627bc09d8a1c86230bc41958310825f04bc4a389cb0276280a097c6ed127a04bc4e146ed8252049c49845bf8dda1bc454645b98b7216fc2e580ec8007028c0014717925a250a347c11f0d1d097e160825e81bb03dc06e46f581621bd2076c0f701d91c3e2b78d668d6b03fc35a4657882a195a386c5170115076e04f81da8e1329e4508814515111c1e4c08a4d02522892382cbdd15111c0e15f87f48e030aec47342db93761c04552403980720b6c53c4701843a297a37fc0a30e711bf637e8afd12360d6457546fd8dfa24341ab89148dfb0d6c1ae8ae48df706ac37cc17502f51b963728a0713a204fc52746e58dca049c09689fe8deb1be466746f381a210d2378c137026624da377c09d014e2562376c9d1149e05244a546eb92b22a240a68a788dd3046c36681588dcf02840518a828d0f1a1c4f946a18d421a3c372c9c70266289a114c22914751b664ee813114f108be36c822e8dc707945fb46e18426009a36fc8cd0ec60aa43d542db945e0b6c53846dd92aa276409d8a0e858f0b1c51246db83c62e0236cc2e1045107c60f88b0f145e0b8453843e987d2281c4e8813d14810fa61f48a1d0262271a1f4c12b07d11b5e094896a8da72a1c4ce83b714f51a363a1868d128204bc4e3468d8252049c49b4035815a00d202dc68d1421016602d80590da629da157c215055d05d60ba82388dab07443ba82a50f3505d60ba82348da7075453046d1840a08e2105c20b0471003601e800c8d9701ac36546cd80ca018421346cb80ce109a364c347183d06ce0d983ee80b7016c02c423b840a08ea35cc6c9131e264410c8992895303fc38c400d80821ae2003c35d000e12a401885ab0b6a0d746a0800d180912a62da8ccc837f12a40df876e834b011c0d2806c8d931c7410d821d14551b164cf892a8d872564508813b13b91b0662e8a108d7728bc4ac812f13b91a36517812713b90c06180896b148204bc4f7447788ee1a321f7c04307dd07be2a481ee8153010c054806c88fb11f454146b7827e2a220f8c1f1161e0b8c63b417f81fe1ada0b2c16502fd0cf6024833d00d91ae601d893081db02fc076453b807a14ea35bc10301ee273235ac0f9020e262a358ca5105c62b32357c11b1abd1ab61ab8cba8d570ccc5d746a394ca0644538429b99021e4414d87608d1f1a843478127025a24d2350c6a10d1e1ff2350c939137a05245024559870a1a842ac8ae08d430d6c1ab890a85470a8c350891d06ae243a350c35906b62bb2151cae7122e0d7457f429f92320d64574428f92b20d9c53f42858332067452b40038666000a0e0c29f11fa07020dcc2a303720a3c1424613882a2f222d9c1190172083a000c3570666028c1c586150c2618042d980011a811a7601689528d3702ac65a837b19c91a660678d248d2b046c211468f8252203226fc4c709bd0fbe056806c8353011c0d4806c87270e5c1c9806c838b0fbc34781bf038a23fa347c80f11f51a3665f8b008d1300f405f8bf288ef11dc23a8afa88cf14fc623420989e615da0bac20902e9080e1d1820283df021413b857283130b340c48c6308ce2e0c03b81ee8d0f27e41ac88f48d0b06bc0da823a8ae302ac65845518146351a004c3a308d2) (ReplayFast.packedGroup 6 0x2c64191818b023e033400f843d037a1ed40928155021a0f0c5948a990a3e07ac1b881d10b0a19c42ed864b074a198414f43a59096206c4348be311650dc645d88b7112e213c29e83fe84030b0c569418b882a062c26b84d909a6142c24e85f70af1062e1ca8888804b135c18482ab09b2134c2638465082a195c22e816907462c64066836f0646007c0128d83024a06f44c28201021a360403a81771a2e2a640f5820d0ad6062c64f82b106e20e940e0876f116218f4588877718761d9a1d2c1c11056116c4114371838a301c414880903a21c921b7c16905560e5430988c9021a02ac27942ab882a0aaa1b0c05700aa0562043c0870945099e1338923076a2bd21aacd4f0ada2fea18ec3b308150c1e0de849c85ef26d46ab42cd817e0edc06d42bd808a2f7a15bc08b04710a862a38dc4853b06f42514289837a126a118c2bf0461004600887850ef61e3414e82890cd23422144c77b0f1a0a74116878f057a00443c28b1115522da446287890896113c3c180090efd08b600887850a9e37ac3bf84510ef623040ab87830f1a0a743aa8780802308b4008878e845b1e3411687830ebe2de2116c4710d9e1e143bc877b0f1a0a74676878108ba0e8c3be84450b1619a45888aa911821e3c14382bd16d60fd43c58789082a346c68942218dde028c52d8900841312140de41ff8e32289a0f7cadd148204cc4f74161837a107c0b084d303de1054203848503fe13f40c2841d07de0dfc6a98023056a0744079871683ff12441cd839903fd05860de841f083a1054248848502c21c8410482210e422e042a4822d00be0ad40e8831518ba1c5a02fc20d0a92021413b805f1aae098a110c1c905122322104c41f083a36e43908b95082a0b5410482b30dbe268459781c917021c0c55889050f221eba0b0c549172a13f426c85690ade355c150816105aa0884106826305ee062c1be801d012a1a82150c4fd0ade0a84166873a85430acc0f8429f90a221ac45a8be310410a261928d9507790886146842f19a508062a383a5078506f60738087090e33f20c4c73d078a1d1a073c0e7010e121c1c288070fb61ef41ca87cd08b60d4c1618189100614dc2868add0c221f9c04482a1059a1e320c4c7cd08b60e6c1cc859b0aee13ec38240e7837a021c2438221037a021c243843d01ce08040c440e7872a0e143e787bf0fba0d4c29585810ce218343078d8905f61b3c1b081d901ce0c2c18e88df180e200409b836e84430764104cdbb07790806043839b037a0e640b4859b01de08220ecc3a3072a0e642aa8cb707d60c8c07781d8837b08040438395090e10f4110829f037908863f487dd0f9e20141fb84571609080604383990736166c27a857683ff166c2bb41dd815e2fc20ecc1850c71021e3f28087162a07fc21e808703ba08040ec86f10942112438082b30dbe102456387e710060fdc3ed4217970e14fc3f14201810e1284216845f043609ec1838cf1004613f407983e883b32c540ec87e903ff11741b841d9900e1f7429582fb03b207fc40241d98fba0e7c403852b0f5a2c5420388010a8207643808589040231243ce41dd810e2c541b081dd0442021c17d843d0942112410b87e710060a243ed42178942117c22486f105f610f40de82170f661eec144c4db188a34aa110c1dd010e2c5417d87dd04420d843f44221900a1494403843d03ff0ebc26d41dd810e2c5421e86570392101c2508449085a10ac0ff82890f7a1f9c3e687ff09de0d4c18682c310f2077433f817d0c1e0dcc0418089178a0882144c4a10892345c28f8355056e0a243ea4409988e164c295867b0e3e1da21fccc6304410ef600f802507550dc62aa8cb686c3102468e40878fca1d8c04342a190061eac36782870f350626150836103121eec3d782c308b615320c4c6550cd22c441b885371bbe14ac1618c3b16da1dfc3e481890f3e1b3c143879486e330ec3e5436185422c9408f800907460b0c2958b6d0ee217743d382e1877617ea150c7d9058614dc2908b6d08ce00243eb4087810e128214fc29f054219ec2cf8655096d0a8622c8c3b0f850a7e29586f1042e1eec3d987af07ee1cfc1708a48842f14ac32a8bed0fa906f63e887d908b21cb2043c29f0afa10f4224842d08be0a843ed87bd0d7a1f9c3e6853f09de0b0c2cb867f0cfa183c04387f90c3e18343218353073e129429782fd116212bc6ed84e70a1e0ee41b083bd042e066c19b81bd07f21a72150c2a10a6e148423385810cde19a43138b1109821f0c1cf83f714960dc451144678bc21f02150c2a10f761f6447487c685430d5429587d5056e0a243808c4908ce1e5c3d184e105410ade29487b2851313bc29583531892083414a82b708ce1f843cb82a709c20a22233c52b08cd1f563e185298a7e232a1aac7d50f621f443e08b79094a14a427782c30cfe13841aa429f8fd212843df87dd085a07fc40283f71496288c57d8129053e31c44bf41ff900e1f7462481fe85f313a426482f88feb028c38847ef9a5a19a23f2c46109411f1e3f2880316f220123c8caab06d2257a1f4c68d0db60fa23b9c56518f11d8e22e84a08de314dc45342df8de20b7c0a28139029a24e216fc6f105be28140a089488de31d8c3b986f114011dce096813712751d8e16f8a3e8ec3116c22c87c28a33145428c475d8ad609721d0c2b70741))))) (q (q (q (ReplayFast.packedGroup 6 0x2402038ca83066e284406e89010dce01c41ad807b0b7617fc1c840dd879229fc0758d730d85030e54380311422030c1d980dd1509030e0188a11150e03dc06180f3150611c406d85c50b6e04dc5428499066e2ecc1e083c914fe05bc53d83570aa224040588d730dde0c8c132416f995204ec4ac41378062284406ec48d0d6d00c60188da3133900c60b78a8701e62a0c018895901ba03dc05f8176806303740798a8308e202ac6388d8112020d8c6c286e7133a03dc05f803114fe0cb409b8a8709120df209bc35b07160ea406d403180622c5453d40dd806229ec0798da3133a05bc54383b3150a123406e816f1b46267454383b3150a123409b8a8882df00c453d80f309122a2406e81378292256206ec5c71b0100c617d8da30062239424986d28063368c4ce80bf01ee03cc541813708e205e40188c7112021b9c0008a870912124c54482ab150900c60798a831b46267407b80bf02f204dc1998031007a11c4377838b1b6618540c685c30c020374181821502de05ec52b417986c636044ac836915121224543817782e224041918b3482e3329c6bb413786b20592079c471091e02e424b849515122a1454380f314f60cd409b416580ea2402079c48f1512125c5428495150e11c40b282f302e22674079833b1b4a2a2a0b8c48f1512368c09f8a1082cb02e42478a8908e2125c5428495150e29fc197813781e636144ce40f3878e0ecc05f8bb281df023400e8a2f1b462844075813f0d862a24231864f0f69038600e8a2e81b30dd4608408d930a277202dc11d090a15bc6cf401d82aa00744ee81331512016c216815701e624040aa801d00b61aec09b89dd02662a246cb8a8301de01dc1d7803d01f22a1c1ad808d0b561c52046c01d13ba03e40aa805b0db21aec01e8133151201dc1d7808d01e62a1c070890102ca05e4545834901b20a2c6dd830481b3007436c81550d7602344ee80f900b600f40998a8900ee0ebc0ab80f301c2365c54180ef01b103864808d9715060d6c07780c701c2190452b817100fa330c0e04171831e05da06cc1791516267405f890102e203642e282bd06b233c453d417182e22a2c0bcc19502ef091c531417194ea267410f8a57042a33ca0b2c43d133a055400e86bb13ba04cc544805b1b2e2a0c07780f914f61b4c16685c50b6e180c1b540f3803a055463886ba811b055400e86bb01e600744ee81331512055435d805b026e02340f886d905162ab44ce842d150e29c46cb8a8301de01dc1d7803d01f20d6c0b285d90b8a0abc00941658d4609ac37183d71aa902360aa801d00b61aec4ee81331512365c23e808c826f00ac079cc71120103be19b832d06662a1453f8a7b00c30dec1ea8c10803b00745448137025a04e44ac8a1114f203341248370803b055c0bc8a85003a0f041f18a7f130a267401680ef065e010402280f902aa018412a8d79076603cc0c140ef814a027c04d8a8312021a4c4ac4061803a0f7c0ed806114e21a8c142831901de241a079c1bd150d018600e83df021e09741268245010a298c0ca8a8b004f1c746a5401d83b605e4542810b01e62674034801d1506009c1bc8da7095a363453f815f090e2a1c1d98712804f05e4542801d1506018408581db01e6043c4ce823312b2026c0948135142229e412b86a302ae009a030c335065e29ec53f82f31945009e538802d01f217642e2842d150e0ecc0e38ba2803b042c0ed80f3021e05e454280f902aa0cdc00e801f004e08cc4ac8129026a284453c82570d460592013ca8508fe0294087810b133a00b403080f902aa023c1b1837b004e095c01c402794fe1a8c59c401d83b603cc0308045003a29e409581351422256403b8bff030e009a00ec179150a0cdc05281db01e6043c538810b133a00b40308067008a03e40aa825714c61a8c01f85af0bb2175c2e2801d12b204a4508816582ca05c40f84165814a267401685ab0b6a24046bb808d885a2a1a00ec99d01f2023400e8077142234646e58a57042a05da046c08d004e072c0b241db82f22a140228155019a2844094812b12b229e40ed8379150611fc124829d018a008c3e980d711ca34dc2bb41db819a2844094895902aa03144ce80bd0036008c0bc8a85011e025403280af150611fc19b81db07822ecc18288e483b701145b2829d08dd05e607c811104a20dbc1d28a7914e234ec68683d919fe284401180210036031412c825702e604a44ce8a630d46256401f817900e6023c04a8d53120202bc5b28a7f150611bc196848503b60d6c5434179805a0de41bd8a8314fe0b242e28d1902f2295a1d7c097014a023c1bc8a82874b094453c836f151204b450880cd151204dc4ac812d14220dc603b8155166e07c21b7c251049229e2128c12b0272284469d8a8881f3041c08280f901fe2a1453889dd044b2674062810b04a2091411283d30a390c8e08680750d850af630b839084cb03dc05f826501b606342e285c90ab60cf43018619151629ec18184d117610aae1e3871085330a6449a429f888a162a0c5ca9909f9009620a8547004a2efc28986590aee062c14f84150a8e00945df85130cb215dc0d88169021e18e4043429f882a00942bb85a5082a00942bb84fd07320e6c24782bd0b35062e27e83990736166a012c4650a8e105426384d309ae0aac012865708ba05a41d1836f0616) (ReplayFast.packedGroup 6 0xbcc55c40cb8632032c0f38a91048e2acc12780d5019e286409e89ea81970c640d580c5018e032c10881e103be0caa0f3c2690036008c0f3823e81bf1bfc65240bb836200ca002c02d07660c745d9862b0c5e00142e085d904d6037a019c345017600ca10ec0f7005a00f419785ea840b008c65a41bb8e5606e60dc8143027e24ba0dcc93b029227020bbc7ef08d903863f882050f4a0aec07087f30eda05dc13787c509d21fb400487df03722de2070c1bb01c108165a782050fd6214c3f887f3058619ac5ed87ed0cd200245888b790fbd08163f887c5040a1fcc1618a950cf6214c2cf8bdb0fd506ee06b87eb0fe206ec3cc82a70a5a08743f984f1057e2f6c3358c130cd21fb429f8b11080e1f7c54a831f0f8906ee3f587f1043a1fcc0dd87a5040e021415087df16f219ec2cf885317b508760dd87a5040b368406b41bb8fe208140dd87f2840b0a0c06b821d0a860814624827705660ada10ec7f110221e6203cc45b08ae1fa2027c4450f81002e01e8199043a1a74009804f0b8a002c03c4179892a06f2074cc7b01d2021a079c33301e5048e0918178845b066c25441738aaa05ca069c10d1779005600a80d281f3005407c4227802a0c1a112c0150511076600a81d881cf005407341bd802a06f20b0c01502c1088600a85d4843f00542d9420f802a1062105c01504fd082600a872083cf005410541db802a0e4a0b3c01502cd072e00a8508838700546744195802a083a0c7c0150afd061e00a84f282f7005431c4179802a17a20b1c0151a6104be00a8226824b00542de4095802a166a03fc0150b3101b600a859080af00542b04055802a1572024c0150755011e00a806c808b051c4e240438e6a18da00ccb05077e2bda00bc95106ce29ba00ac6bf002a00640218045050216fa00ac049008600641c0869f008a0d84350868f002e005409280570d8e116c00c8049008e010c0228163178a1acc008853d01120ffc04a897705160c3436286a704960fc200cc3610092011c00c8c910d65006600c86a90892015c3638b870cf6167c34586970886194a00cc44900ae1b1c021812f11921174216869f0d4e058c3598b79061a015c36384ef00aa012400a80190cfe183c03f869706a60db41c285591342128a097c12f02c61aca097c12f02f21174353417980860c34464869e825f01240218045025d058e02480471921015e0b1846100aa015c0ac8043008a16fa0b1c39d0d4e015c02a81630d5212e435980490086055c1f6869f061a29120bbc4ef04dd034e06986e1024905be5208a1d025a2b720b2c95706ce2a0209bc4f1058902561b18095059503e6244820881e70d643a240ef828a04fc4f140e196ca08b206eca410dae2872066c3371995023605f88ae8063070c34e401d803a00c4517407b822e042c0628b3316860f4c0b94071821a3562018c03102b900fe0628cce806300fc0188a85020601c44ce4031807e01ec517810514e200c44ee80ff044901ee03d848d0e1200fc01889dd04a60334085808c819b00fc01889dd07ba0f4c28e8085166602364ce8101049229c203dc03f011a00c44ee807b019a28bc6d1899d020604045428a711a760f4c1248b311b021baa066c0f9007d01ee01889dd0cba038201fc0e1007e2a1424b8a83091a2a2401889dd00f60f6c53f8365065a01041e9808d150e11c40668a111b4626740168b311b021bbc375824904ae1a8c0778db2819b047c01889dd007e2a1403d83db14fe0f4c1ee83c1091a2a2424b8a83011a2a1c23887090286094c4ac851d010a2ccc4ce86ad14f6182c48085c700e501ee01f8a85091a037201fc03113ba00fc4c2899c807f038403d808d07e600fc24c80b9167900fe01889dd00f6023454383b3005a11c4247825d15060cdc0668a11191a030468185c1078209246928021049a298c01f80f3198e18840c78a8b0712295a079c1e7044103362478a830062277403d808d150e0ecc1c380cd08c604da03dc08d150e0ecc1f9803113ba01ec6468a1101c21974079848f08c6033454181379b021bba079c08d093202e4018873313b9033601889dd0cba0f0408680cd011a2a1c238848f1a86118c5418d81051e1c44077c35b02c901ee0708a7101de24040468a87076611c42e4861905fe2a2c2e2803113ba0434058807b01e60d342fb81a9031a298c01f8c7d1b3a29ea079c07b0062277453880ef1202023454384710b9218642e2802d15060cdc18e83c11a4a31c411985d90d460a1412b831904b62d2203dc0ef120200c44ee808d150e11c42e48619009a0c741e0865d142201ec5418c710ddd01ee2478a8918e201ea077c0ef0062277400e8a2f021a1a92077c5c90c3217142db83f3011a2a1c01889dd08e22a0c251833706b6043418e855107821b02046c08d150a124c070408d8062277402283f3037a122404683c101bb00c44ee865d14222a24692801b01a201ec061c0ab1116023a046c03113ba01141f981bd092a2a0c244810d011a368c32e8c0900ea24043738cd1133a040c016833707e600c44ee847104661bac12482570d4635e43a583a719f62392046c03113ba01141f981bd09122844544803113ba04340a18cd112b101ee0a1895880e30234018c0e10062284403884890d6d01c623880f300622a1c09b8a850932030c4ce8071150603bc3d9835b0dea)) (q (ReplayFast.packedGroup 6 0x35745598ab9049200cc6bc8cfb0bdd012e02580d280af0ddc55f404b8046003c563810d00061254564804b1432368c60489ad00ea0ecc48487b106ba2ae41a28cf68097000c24a8023023e2d1a011c65d1432000c56580230083050c4b1402380463494068801b0cba030a01bc19114d1008e32e8a1900062b2c0a1807112c5003e0ae84930006003c32e86f31a49003e0ae84971582124c238810d00062b2c1e0841307b62afc1968365001e015c00e80a7004602c40b181a7036a29a456684b3071e1894189400f80062b2c0ae84710926125c56083c107b62afc011800f156601d40a28a18801f2a441ed8abf02ba104c1e084931592125c5608471021a000c565807b135a0404011807502c6003c50c40239592182c484400f831a018c03d89ad005a000c56583650d5a182c55c8909001e029c04e8a751916258a007c32d0082169c3038d611341000e001800f152201f450c8023091a0f6426a8d0d135a04046b78abf008234e4560804b006e2424058868280972a440c9819d033229a453a80cb14b900de35586af1571008e0018023006e24240518ac1091e034a01bc0230006043401b804b18e2123c4b1809d1581008e5638023121226140018037159226b41d9807d143226b4060800f1522042402d8abf00820cbc663819d033229d437d8a5c80b701f450c80c1000602c40078a91021204346b980d50466331c0c681a10ab62b32011c00f15222b1c084807d1432000c086806b157e0f8c06a8d430216008c05e89ad19462b0405280df06b22ae402d8033198d029658a8df880d701f450c802b001e2a4456381090006043467f8041065e02942ec85c5016a02ec4d68df91a32372c52e821500d502ee072810a816b003c5488ac702120cbc0158041014a17642e2807d143232944c289ac814b003c019407d8006043432e80751212368c1f18abf135a003c5488d3b0d6a2b1c1e08d7115920ecc0258471091e2b041ad81df0fe9012e0708bbd0ea100de05884e2801f003c4b18003021a0924559824d14d207540088a9903d9003e0018005821a3342001cbcf1476001401b807d157e001451d80a51522041405a8ac701aa02ec1bd8ca9095a01cc0858ab91bf22b04484800f0096000a05dc07d157e02d456380d51476001405282330216003a05ac07d157e34ec50c8341000a28ec0948d0d040a258a03eca3b00fa34ec50c80b5152204a40958d0d12c62acc00d846b05ca007205ac07d1a7603fa03ec00502162b1c1978a3b00820014052800f006f0e1c50c812b033500ce548819900f9003e56389ad001e0ecc0b68ac8801f28ec0168a91020e003c2ec8ba30b8a071a007ca91032629a412b8212800b28ec05283c107b20f8c5638abf020e010419780fb135a00b40078a91006e0014564803304aa102c315826b129901f603e8a5c806f2b1c19780411476041c5f381f1152226b40168ac709f62b342f781a118be37946fc40339bf2086c0de80d6801f03ec4d683d9158e0f8c55f832f1476041c1e08033016a00dc50c8249156610b456483b3063a04d45d9862912c6003c303863500e500de05a825d01f626b41ec8ac707c62afc19780411476041c1e080a51a0603045648bb31bf206f4042863b01ae18bc2b58acd00d600dc52e40b584ba021401980fb07b22b1c1f18abf065e010451d80a517ce328450c80b5003a0b740cd40b5821e02d40ca8acd135a02ec1d88df9045a2972019c3d900662f9c0cb80ff81fe066e1248ab2832f28ec1248d97156604d44b14033947602941e083d907c62afc0208ac7065e03ec019816d837a038207fca3b02562862019c909135a00b451d8ac7020e2b2423d83b3176609540708cbd031a128c1248ab900660b5a052c0a5013e026c56089090d26258a07dc3df01cb05cc59940d5866e03546518ac080a703f41e48ab9159a0cc4015803d01f629d407281cd07ca17f42f98607062212ac25884b3099a0d8c53480ff00a5039601e8acd15720f2407e80fb14ea0fcc178833100560c2c0b686070c5210342f784d10b4e027c0728a3a82db03ec53a833100560c4425584b109661324265836314d2317c07fc8190132258a07dc331005602840cf85a90b4e317c2d88607039a132418840e581fa0fcc55c805706a2326c238849519de0d7456440c7935a11c424a8d011591031609f8aca815b31c44b1407d9522064c0d18a6880b701041198ca9157d00be1a3805b018a00ba02dc05b09162b0419c832d159a2afc1ea8d6480b70474211842907aa15bc55f8331159900be4f589ad00fa031c1e0811d005e121402d8df5159a066c072809703ce083c61c8a3a80fb27ac06383c1023a26b4017834700fa28ec0f380fb031a065c0238a75015a08a207dc9eb01cb03dc344407d959203dc05f803d023a05b42468057003a25e40cb89090382028403e8cc7088a10fc41a40c582da0d1c0888d3b07b2109c50c81e11476079c06289ad01fe03942b686c9195503964d6802f02da2a445ec8235033234643488c30818b0f640628b33036e1372063c16d068e078451d80eb01f6045c21381271432031c0db80e5010a0c842b981f1036608a207dc34703c228ec0f380fb0d9204c41aa8ab281f726b40b68a9117b203ec31f41e7814a026c560872312c50786246869483bf0d8c1b38d8112c503561978335157e) (q (ReplayFast.packedGroup 6 0x1be2a485750436361c28c806f189210f4012848f01d21e4c21c843d12b619742888263056208fc10c827080df31242a4843d004a126424e873107360e646f2809502ce15dc28c857509a6136419381870bee044c45687930a22098c4ad8435056208fc10c818880d732cc403406180c20a5c028841f093e197c54c8051172a13f42698cf10dfa1edc3de87b10f721efc2978bd080c30e6c245841f030e014420e84330e6a082c15a405f8e1a10e202bcd230785014e159805f056901462498161090a124421e841d083e0fcc012805300ae124c0b08491090a10f420e841f07e600943ed87e70f7a0e7c22a80510f9a08241bf80110eea1fe404184f1058214bc17e8403077218742ef4057892605842428b95100d014e5ca88070fb61f9c3ba87bd0a7e0e7c02882090022199c2788c51058205f433f867d17aa178c31387ff08060f2c041837f0f99014627e84df0ff101363cd804b856a074400040418aae1d2201fc33f09ae13f201bccf11bca13f2013c241004d00ce0428d4f0da100be28a8736804712440bc401388b20062007c00f13d2285c09e8ab0801f03bc50a814b137d002e2e580cc8007018c3024001801600040118a3a8003002c04b800112c602640408908800331c40058909009a028c5608001158e003c00189eb135a02fc00982f5018e0572009c379091e2dd46c6400b8026000c1148cb90015004e005847100022b1c0098acb08e62b040178329065e015c6c6402f80022b1c0058013159611cc56080af08ea28ec00182f508e227ac00789ad01ee00b401e80331bf20d142d6802f1b1a2c5417785a706c6168455f403380022b1c0058013159611cc56084751476000c17a803306c60ddc55f8037061e12ac17785ad157100de00189eb001e26b405f80f7198a1822019c00313d6360409f8a18805f0d140194013801611c40008013157e00bc0ae8be6806706340198119008d00be0008ac7000627ac238800f06f201cc6c78909068a0d346fc80528027002c000800313d6004c51d8be71b2e00fa009c00b08e235cc2b889091432004c19f8d8e80272b0458a8001000627ac00789ad01ee2ae46fc835901bd002e0008ac7000627ac00789ad005e2afc00585cd0ba5002e0008ac7005e2afc00789ad0016004c1d98ac9000627ac30a80371476049c50c822902622acc319801d00de08740de8182806f0004563800f135a002c00983b3159200dc560849501c100de0208037143101060178abf00022b1c00789ad0016004c1d98ac9000627ac02084890306087409d803304c2258a020c003018a27aa01bc001158e00bc55f832f03be0e3a017c001001e002c0528013800627ac00785b91359002e0008ac7000627ac00789ad017e03dc01e83c105ea0f2455f801301b617140058d3518fa0104560400b800627ac00789ad017e03dc00980db0b9218642e2861700022b1c1e48abf05ea0f040288411001628ec0178a910bde067427b8a74805f01440c68119005e2b340cf8a75016e326c19e848f09122ae45608759159100be08c800313d6003c4d680bf01ee087c1a18ac10d36058c4b1890902e235c4564401380022b1c00189eb07922afc00780a4801705540008ac7000627ac1e48abf05ea08a4093813106f62864559803717ed000603580011476008c238800313d6003c4d680f7005a00f41148127026204cc50c8ab31596012c319848515820074564806f00160b942d585d9011a2a4430a85c5076e04740098ab9042a0d1c017870f14ba2b340d6875b01520d6c484400b800228ec00189eb024e28640258ac102662b2c114832d06662afc0308ab8800301ac238800313d6003c4d680f7005a00f408d8497091a124c5608acb159231b409f814b01562864559831718e2360431981e512120d8c00e8a6901460d6c00081911b662ae41968339157e2b343288405152229740e0800a80df06440ce8a69048e2a42035c15d1476016e0ab80e0809728ec00189eb045204cc6cb8aca801f003c025800f00b62b0405c8113000627ac09f815b1595016e007800313d6016c50c806f015601aa037c06f001e044c0388bd700b61c3421a4071822635b2037c06f000627ac02d8a19001e1e84062406f80de2b1c19b890901462b241ad83850ea2016c50c8d470b7617fc1c5836300e2286201bc6db03ca00dc00e4071801e000c4f58ccf003604ec3da896280df016c50c800313d631c4035c13b12c5016e6d1800e8097368c50c404181b22ae2007c04b00822b1c0078a3b00b610b4564847b01c1016e02081bd0006003c02084a31b2e08a2025ca191476000c09389ea808328ec00189eb19ce00fe0938a18801f000c4f58a3b02662b2a001c00f1476000c5658dfb027204b45598a190c661d0a011c09f013602b4484400f807e000c565805b1432003c4848c710081003e007802307822b1c0258ac1066e000c5658473135a016c50c80c1176637e40518b15157e0d940358615071d01ae0078ac700962b0419b80230782000c5658473135a040c316840f00b628642e18dcb028a2acc124826d1521016e007800300962b1c4d68103005a2b0419b8acb021a302403a8909014601ac119896300b605342da8ab30b560924019406b862e36dc5a6405b80962b04051800f158e040c016833700062b2c2398023078208cc4b1806f029a) (ReplayFast.packedGroup 6 0x1f2043c8c9072a0014112404f809e1eba040c5550d9e11741d182c308b613bc04383eb01d6009403880910b2a19ec2cf8581087a360c5a381d9023e0202043c4ef08b60b0c038841507e61b3c04885950cfa19ec318859f0b021fdc02685370a4d020624d8155029e165203ec26d03ad01ee4648b2500e701dc1dd82d880e300941d180710fb6200c14382e10f5501c6367804c80df033c55040638222018a034c2ad0536000200bc017137217b45744065854a0132031c5491aad003e00787be80c301841af8a4e80c3052c09c89d080bb11740f74059885e1ca2022c4cf0376011449f405587a605ca029c64d0475011e0188047040e0a4c02a808701ae014c299403f81ee00fa023c047040e00c414984fd19ce08e43678d6480ab00c4023820709fa31242b1856f056d011e1038293008e015402c8031010a339c04389730cf2018a02cc207010a151c28e82930e1a1d5a02ac047040e0154673829280ab00c402a8533010e035a02ac031010e0004103829310a6014e2168476808f2d3c103823d0472011c14880530ea5011e5a2803100aa021c0238c49085a14cc06b4047840e011c11c4055840e08e402a80850c660f4412485be80ab081c11c8031010a01546a78431085e127a02ac05517ea108202ac207047200c40438061008f092431985be806313e402e8b4f00b2015410381f109ea2d1414980310456011c000801d05c61ac451681bf1485011e1a2804700c7111c176403183e2092410a817f0002007465082e30d62292c4cb89d111f2067c19d803d014200c2023c39b008d017605c8b3d00ba0f3a030c42d02ba0bb202fc1bd16a101660428d1c80ab01545fa820700aa08e408e823d035a063a02ac11700b2063c1038cd500c6045c02a834b008e07c202ac055039501662a4808a80ab06c41f34053835631fa023c27304ea011a021c2b30dbe000201fc03d005a186a01cc3a101b9001e19a8006806f00342bb402780d200dc09d813f004e245c477891f091e363a013c027123a046c48c811300720ecc4784039823600e401b813f0276044c47788f1191a172430c891f021a046c07a8069066e102c1e0869b0cc900e623c8918806f043447a4027821a23d409f815d01f2247a00cc1b9029605340a28926802f01c44dc401385461ec2007c4590f65003601c800d167a02ac464400d807204640ac8013007202dc0558027092a003c0f484fd0ad600942b282f70aae134c3228327012e03e45ca8037003201e400684c701f211c457a8299124603f401f804300a6059410e8191002d014e53e8af314da064419b8d78808713ac186866d12ee19240a3867d058900fe07c847115ea33c4133841b11aa21645d1830d03ea29f200cc02701f22e543e780250ec200e405b8027092a13f42b580250aca0bdc26983270f8603e400c4013807202dc0558027092a003c0f484fd0ad600942b282f70aae134c3228327012e018c07c8b95023200dc238803f11a2004c461403f807e218c4cd88e2807f00342ab845b15ea0a6449180bf01fa00fc13b8d4f1a5e099c20d8ba307c20f2453e819114d900fe22d8200801f00e40138495016e009407c84fd04861c742b5856505ee09dc123842f052a0ab414d800e804f00e401b8035004a11c401f839b016e02ac24c84fd0eba009c121871d08620b1a013c0b709fa134c19380ab03d21d7405580b7012e04642ab801100b2010c29c8431004d010e36e804313aa253c09d8a0a808706440e7897b12ea248410e8932807f2cf401cc043010d00de01b808707360e6410584be806f045425f877304fa05ec0c54035805e10f43d8803717aa101c2698b15007e15dc20f841d006a06941cd8038807f10f401b840717aa151401f804303fa23240298065016e2d74251856d04861472029cbe5139100fe01b84d3080e13f401f8072806f00bc01b87da80870e6c1cc8094807302cc1514037887a00bc3d880390a0600943eb87dd0fa21c4c3e0803706a6131c02183850a09010e01787b106a6140c3ee80250fa211542748541094e15ec21e84fd0976163c33f860f09ce0dcc0e9801103f207ec03f81250b4a15da01cc02508be07243988d83096a0c9201bc02f004a1f4428187dd0fae196c3e04035808613f2017c0371bba107420f83f3004a22b4281839f007208240178297056a01840358011010a112422f82c30a7e13c409b8b810cfa189c1e68383061601ec2958d26805f107420f8a99004a00d401785690ac613640d98d57019205d437c8052805f10f420f8a99006a10741048025005e1cd45988b8100be015424581ab086a08dc6998cad00a5017e39a8a99087a009424f8d7f087232b439c86fb00a71e4c11786b8806b107c20e8209087a0094456839f0a0637741f982210ace15b424f80350892117c0358011058614fc27881370cfa189c1e68383061601ec222852b1bee1d9201cc06f087a009401b841f00fa07c401c853100be014a03ec41d0ade13f4039c39b012901be21e8503004a22b401b8ddd083a123424b800309fa070c6b285630866146c03082b719e610f403584590dfa07143b240618a060094456806108b201aa01bc43d189201bc13c827b02f6021c0748a99006e0ad4039407b80221f343ff87bd0ff2022418682fd12d901ce36a827080df15dc21e806f09ea128a038c3b31149)))) (q (q (ReplayFast.packedGroup 6 0x56001848f091a12246d880751b460c240094003810e00540028003085e368c0058d810d9e197400d85310065000e00a800b000a000c6d88d811b46008405c85f7167a001400d802300d20acc36840238062021a010c00b002a36c4003849916a2046c21380710129006e04f86ed12d605244f74015801e0054005800517e20774112849f00a21b3200ac5bf015e0012007c6cf010d002e1ca845f002a08940308159010e003c005845f072a00541128da300ce046400d804f0cba05d41458052803701a41598174802b002c02781c9072a117c00a86f70236127a00ac8c9001e002c02786cd17fe0e540e48077085e1b2c1dd801503c6117c249874f0075005627e834f097a0c6c00a851c801f117c002400b88be001400d8051001e002c22f849e801f003c00d8023025e2cc413c8734801f006c20e841f08be008403480270046003c6c18122804f002c02f801b0ad2158c20f802100d2355c22f849f085e334c146803a8043117c00d8ce70016008402c849e8043006c011812f1662146c342401b8016117c113400f872e076c0d48090801733e4007809908be0014007865d0015003e025845f000a1b3c32e845f000a368c29a8cdc8017117c002811f02aa05a467c88070fce0b0c22c853f0b261a042e8815101062322003cb4f0085001621b80050016001c09f814300de003c54c810d126d003e0078005013602140058007027e050c0378553126e1b3c34c400f80de36c4001801b008a008c5e54005803601bc0018db1008a00140468c1d18fe01e45e5400581361b3c0378c71001600146d88007027e011421b874100461a1c007401b813601bc0018db10016001c09f8143008a009400d8937015610ec03f8166803702140314019805e1dd2003c06f000e010c00c8d250042006c0244019862a1b3c15a4007800e002c4ff813d15b9001e03e806f000631fc014800b00de31c40558159004e00ac00c86230bea1c9c0018c7f07e601142388499154a00744dd89ff0116067405083b3000e14ec57780a515ed00a6005806f18e202ac0ac80270032188c2fa83ad008a008c00e84fd137627fc0608aa5033a02841f98b0113760cdc69a80a3007d0066582806f023605640558db1000601b403981c3001602b403e898500aa0ad4111400b944e01bc6d88003001604340b18a990bee00144c2804508e225041198a21131a007427e88f7029a0da40168a1d0492095c5098a0d0d46040401480f31412364c50f400b80f601bc02284370926008c00c800318e202ac2fa862318fe056407a8a23003a271c47b8a13144226341e3803d01da0674005409b813601a200cc01916be01a200cc06f0032188c5a08517087501be022822700de0b7c350805500d20ad418a40558222021402a82591aad01be02186e500de02c4059804500461272059c06f008a1b9411280b180aa026e10682b5052501be372809b00de01a4022849f037a2a8463180d11116191a04dc04500f3008c21b406f886e1b9402281bd010a01bc12c8078808b010c18a809b0569006600c8044815f34cc1134031851600c2056cadd0282260a054ca4d13f604c456d40a78a460be202bc44d00ad017e20a805e814b0bcc2d6406380c6312201cc3011a7600e2051cc071b260b6a04fcadd1306051c4ff4091835e05aa039c07302ba1054367892480e71ba413b808680c302e4055837e80af01343d4404f87462324592855500e500362b7800c807701840f7402f8ed2015c3bb804d00ae00ec64e829f0b16013c04887b3005e14fc22c8b79073e207433e83f70c4e0f3441f830b1036072418688148123013401d8c9d01c1013e410804f01c100ee02b87770cd22c445bc82c3152a2da401d8091009e1daa048c09f105900ee16186750b4619cc21286690b9e2c44337861f0a5601340ab8441090222f4229809105d20bac20083fd0b26029c0ce850703ee37242f2803b0bcd027e4128009106502460ab844108a6120a01dcd990076054a045c9fb160e04fc512408185660f0c15a405780860134040805708e2016c026808b089a1d543b4408b840e0214101876a80af015c2a78043041a0b3c04681811016057402d8825011631ba02bc09102ba016c2a78dbf05a6015c40982b30e5d015e6db8057056902460488042809b0aa402182a7009a027c3bb86cf0ed62de433d859f014619543b240a385521da204fc29705cd026e14b80e1013e114c0518c630022026c220805b04be1da2051c0e108a619dc3ba809d07f1027e10380a3013e201a051c29718c600440518b4f0be1028e07087870eee1da402d82b9163a1daa04fc2cf0529026e070809b0cee1dd404ec70b1895026e33188bc8133013c403409782ba016c5204095806a2c1a020c15d008101ae03587dc81230b44046c4611615022e5fb8294810f0ad436a800081030ad4000405d98c6017203eca2713fe04ec4c1407b938e05244a0407982de07fc09c8145140d01c63b080790f9d004e00b801280bb2fac63984a2809f00942aa83a300f60b0c0408071010e104c20b86cf004a02442aa845d07461634027807d0b0219a45888b690f92022c1dd843b05b2017403b82091709017668e82d500b9022e0c2855501e232bc0af84c507761d32043c0250aaa1b3c22e83a30b1a0fac043807d01ce08946c181d880fb055402687cb054e) (ReplayFast.packedGroup 4 0x3c0068013185219f433d86270b3e33642c1859d0a3e140429087d107061eea009c003001e13fc3788be500b608c4008400d800600040708453001e003410b8c28801b0004070867b0b3e33642ce87b08007012c02180851a3a005400380e10fd2015c3ee40018086000c22e80f90026000400686cb0d9a005c01c801b00421a3200dc1111afd005e001848b08ba002c00d8bf1011e10e42fc801f0a2e1b6c0f28d53098a0d3a000c013000603e400584a30002365c02e40018016000c22e8001002a03e400984a30586112401180eb021613e400e838503d621c42ca867d0c4e009c42a885710ba213c00b8c4309863044432840710c1009e0f988270112252c4b582e51b55008e34680210601005600180f9009a000c00082c308ba112400a86f10b2600bc33d81770b3e1fdc2c340158026003425184f5006d0036009803500061174005848b083e00546bf80a90db613f40068df28003009c00180f90016001c00080130946008c1cd8bf100d61c6a000c013004e000c07c800b000e128c021800100ba01ac383400180620a2c6da8000804f000c22e800707e6201c3f487bf0fba0e343fd40238bf2010a010c087008614c4023401b8006117400586cd012500562768c5d0e0d004e00a80030912123424780e31b6231d40098c1f09c9)) (q (ReplayFast.packedGroup 2 0x3841fd83c10cee0102006c003000e201c3fc800d0fce14fc22c8011185219f430f87db001603840018b0d0f790046001800d0fce010c00388070eea1f3443c867f0bc6316400881210a95003601283a30a8e010c1e18003000e201c07084530eea19dc0408065013a157a001c04d0006000407084530032) (q (ReplayFast.packedGroup 1 0x140ae8021012d0026001800d1006001c403800b01c2114c630867f0cfa192c31880110fce0e8c23480090ff21ffc2aa80a68023000c00688030016) (ReplayFast.packedGroup 0 0x6001c40382c30002003c004800708de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19306 : (runProg 6 (evenMask 217) (s19306,get4 s19306 0) p19306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4897 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 Z1242 57),Z7298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2255,Z3635⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z5540 u126 126),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R Z1446 u96 96),Z7675,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R Z2477 u64 64),Z3885⟩,⟨⟨(R u4 Z560 4),(R (R Z6828 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1736,(R (R Z7841 u64 64) u128 128),Z1736,Z1736⟩,(R u57 Z2917 57),(R Z4382 u106 106)⟩,⟨⟨(R Z941 u27 27),(R (R Z7033 u64 64) u128 128),(R Z941 u27 27),(R Z941 u27 27)⟩,(R Z2028 u119 119),(R (R Z3179 u54 54) u64 64),(R (R (R Z4774 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5137 u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1310,(R (R Z7387 u64 64) u128 128),Z1310,Z1310⟩,(R Z2289 u106 106),Z3712⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1507,Z7723,Z1507,Z1507⟩,(R Z2505 u128 128),(R (R (R Z4009 u14 14) u78 78) u106 106)⟩,⟨⟨(R u109 Z644 109),Z6897,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1813,(R u57 Z2947 57),(R Z4530 u114 114)⟩,⟨⟨(R u4 Z990 4),Z7123,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u57 Z2093 57),Z3337,(R (R (R Z4816 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5233 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z1368 91),(R (R Z7460 u64 64) u128 128),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2360,Z3778⟩,⟨⟨(R u1 Z392 1),Z5718,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1562 32),(R (R Z7758 u64 64) u128 128),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R (R Z2660 u113 113) u119 119),(R (R Z4045 u14 14) u78 78)⟩,⟨⟨(R u15 Z719 15),(R (R Z6931 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,(R u68 Z1853 68),(R u57 Z3013 57),Z4610⟩,⟨⟨Z1088,Z7179,Z1088,Z1088⟩,Z2189,Z3413,(R (R (R Z4849 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5305 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u91 Z1390 91),Z7574,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u109 Z2430 109),Z3860⟩,⟨⟨(R Z487 u78 78),(R Z5809 u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1618 32),Z7799,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2729 53),Z4198⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6998,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R Z1949 u54 54),(R Z3078 u64 64),(R (R (R Z4752 u14 14) u78 78) u86 86)⟩,⟨⟨Z1161,(R (R Z7247 u64 64) u128 128),Z1161,Z1161⟩,Z2230,Z3539,(R (R (R Z4870 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5063 u86 86) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1270 121),(R (R Z7319 u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2261,Z3644⟩,⟨⟨(R u15 Z301 15),(R Z5566 u114 114),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1471,(R (R Z7686 u64 64) u128 128),Z1471,Z1471⟩,Z2484,(R (R (R Z3978 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z566 4),(R (R Z6847 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R Z7852 u64 64) u128 128),(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,(R u57 Z2922 57),(R (R Z4490 u102 102) u114 114)⟩,⟨⟨(R u91 Z961 91),Z7042,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2034,(R Z3183 u54 54),(R (R Z4779 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5155 u86 86) u106 106) u126 126),Z35,Z35⟩,⟨Z1327,Z7400,Z1327,Z1327⟩,(R Z2294 u106 106),Z3725⟩,⟨⟨(R u68 Z361 68),(R (R Z5678 u102 102) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1515 32),Z7733,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2576,(R (R Z4024 u14 14) u78 78)⟩,⟨⟨(R u15 Z707 15),Z6902,(R u15 Z707 15),(R u15 Z707 15)⟩,Z1818,(R u57 Z2951 57),(R Z4554 u106 106)⟩,⟨⟨(R u68 Z1006 68),Z7132,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 (R u109 Z2126 109) 121),Z3352,(R (R Z4823 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5251 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1373 91),Z7480,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2401,Z3787⟩,⟨⟨(R u65 Z421 65),(R Z5732 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1569 15),(R (R Z7765 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2668,(R Z4122 u86 86)⟩,⟨⟨(R u15 Z723 15),Z6943,(R u15 Z723 15),(R u15 Z723 15)⟩,(R u68 Z1860 68),(R u121 (R u91 Z3029 91) 121),Z4662⟩,⟨⟨(R Z1100 u54 54),Z7192,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2198,Z3420,(R (R Z4854 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5358 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1394,(R (R Z7596 u64 64) u128 128),Z1394,Z1394⟩,(R u109 Z2438 109),Z3873⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5845 u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z7811 u64 64) u128 128),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u53 Z2817 53),Z4218⟩,⟨⟨(R u65 Z840 65),Z7006,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1986,Z3092,(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106)⟩,⟨⟨(R (R Z1178 u85 85) u119 119),Z7254,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,Z2237,Z3566,(R (R Z4875 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5081 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2268,Z3686⟩,⟨⟨Z330,(R Z5654 u102 102),Z330,Z330⟩,⟨(R Z1496 u125 125),(R (R Z7696 u64 64) u128 128),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2491,(R (R Z3987 u14 14) u78 78)⟩,⟨⟨(R u68 Z581 68),Z6865,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1789,(R u121 Z2930 121),(R (R Z4505 u102 102) u126 126)⟩,⟨⟨(R u4 Z976 4),Z7071,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2056 u56 56),(R Z3233 u64 64),(R (R Z4785 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5172 u86 86) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1333,Z7434,Z1333,Z1333⟩,(R u109 Z2334 109),Z3732⟩,⟨⟨(R u68 Z371 68),(R Z5692 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z7738,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,Z2613,(R (R Z4031 u14 14) u78 78)⟩,⟨⟨(R u15 Z711 15),Z6910,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u4 Z1828 4),(R u57 Z2955 57),(R Z4578 u106 106)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2147,Z3359,(R (R (R (R Z4839 u14 14) u78 78) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5257 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z1377 91),(R (R Z7488 u64 64) u128 128),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u15 Z2410 15),Z3806⟩,⟨⟨(R u65 Z428 65),Z5746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1594,(R (R Z7775 u64 64) u128 128),Z1594,Z1594⟩,Z2681,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u15 Z729 15),Z6968,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1865,(R u121 Z3039 121),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨Z1137,(R (R Z7201 u64 64) u128 128),Z1137,Z1137⟩,Z2216,Z3465,(R (R (R Z4859 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5401 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1413 32),(R (R Z7642 u64 64) u128 128),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2454,Z3877⟩,⟨⟨(R u91 Z535 91),(R (R Z6747 u64 64) u128 128),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u1 Z1663 1),Z7819,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2821 53),(R Z4246 u126 126)⟩,⟨⟨Z882,Z7013,Z882,Z882⟩,Z2001,(R Z3099 u128 128),(R (R (R Z4763 u14 14) u78 78) u86 86)⟩,⟨⟨Z1182,Z7269,Z1182,Z1182⟩,Z2241,Z3594,(R (R (R Z4887 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5131 u86 86) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1299,(R (R Z7361 u64 64) u128 128),Z1299,Z1299⟩,Z2276,Z3696⟩,⟨⟨(R u4 Z335 4),(R Z5662 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1501 32),Z7708,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2501 u128 128),(R (R Z4005 u14 14) u78 78)⟩,⟨⟨(R u68 Z589 68),(R (R Z6877 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1802,(R u121 Z2938 121),(R Z4512 u102 102)⟩,⟨⟨(R u4 Z984 4),Z7087,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u120 Z2073 120),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z4792 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5185 u86 86) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1337,Z7450,Z1337,Z1337⟩,(R (R u109 (R Z2346 u101 101) 109) u125 125),Z3762⟩,⟨⟨(R u68 Z378 68),(R Z5701 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1555 32),(R (R Z7747 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2637,(R (R (R Z4041 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z715 15),Z6917,(R u15 Z715 15),(R u15 Z715 15)⟩,(R u4 Z1837 4),(R u57 Z3001 57),(R (R Z4583 u106 106) u126 126)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7169 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2157,Z3378,(R (R (R Z4844 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5276 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u91 Z1386 91),(R (R Z7521 u64 64) u128 128),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u15 Z2420 15),Z3837⟩,⟨⟨(R Z461 u14 14),(R Z5796 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1611 32),(R (R Z7790 u64 64) u128 128),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u120 Z2710 120),(R Z4178 u86 86)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z6981 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z1937,Z3072,(R Z4702 u126 126)⟩,⟨⟨Z1151,Z7234,Z1151,Z1151⟩,Z2222,Z3527,(R (R (R Z4865 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5525 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1429 91),(R (R Z7659 u64 64) u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2465,Z3881⟩,⟨⟨(R u4 Z551 4),(R (R Z6792 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1706 u101 101) u113 113),Z7834,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,(R u120 (R u118 Z2901 118) 120),(R Z4291 u114 114)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z7021 u64 64) u128 128),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,Z2012,(R Z3104 u128 128),(R (R Z4768 u14 14) u78 78)⟩,⟨⟨(R u120 Z1215 120),(R (R Z7282 u64 64) u128 128),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2246,Z3616,(R (R (R (R Z4892 u14 14) u78 78) u114 114) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4901 u14 14) u78 78) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u57 Z1253 57),Z7300,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2256,Z3637⟩,⟨⟨Z281,(R Z5542 u106 106),Z281,Z281⟩,⟨Z1447,(R (R Z7677 u64 64) u128 128),Z1447,Z1447⟩,(R Z2478 u64 64),Z3886⟩,⟨⟨(R u4 Z561 4),(R (R Z6838 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1738,(R (R Z7845 u64 64) u128 128),Z1738,Z1738⟩,(R u57 Z2918 57),(R Z4398 u114 114)⟩,⟨⟨(R Z942 u27 27),(R (R Z7035 u64 64) u128 128),(R Z942 u27 27),(R Z942 u27 27)⟩,(R (R Z2029 u101 101) u119 119),(R (R Z3180 u54 54) u64 64),(R (R Z4775 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5138 u86 86) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1311,(R (R Z7391 u64 64) u128 128),Z1311,Z1311⟩,(R Z2290 u106 106),Z3713⟩,⟨⟨(R u4 Z347 4),(R (R Z5671 u102 102) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1509,(R (R Z7729 u64 64) u128 128),Z1509,Z1509⟩,(R Z2506 u128 128),(R (R Z4014 u14 14) u78 78)⟩,⟨⟨(R u109 Z645 109),Z6898,(R u109 Z645 109),(R u109 Z645 109)⟩,Z1814,(R u57 Z2948 57),Z4534⟩,⟨⟨(R u68 Z999 68),Z7124,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u121 (R u109 Z2121 109) 121),Z3339,(R (R Z4817 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5234,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1369 91),(R (R Z7467 u64 64) u128 128),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2362,Z3780⟩,⟨⟨(R u1 Z398 1),Z5720,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7759,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R (R Z2661 u113 113) u119 119),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨(R u15 Z720 15),Z6936,(R u15 Z720 15),(R u15 Z720 15)⟩,(R u68 Z1854 68),(R u121 Z3026 121),Z4620⟩,⟨⟨Z1090,Z7181,Z1090,Z1090⟩,Z2190,Z3415,(R (R Z4850 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1391 91),(R (R Z7577 u64 64) u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2432,Z3861⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5810,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1620 32),Z7800,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2732 53),(R Z4206 u102 102)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z7000 u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z1977,Z3086,(R (R (R Z4754 u14 14) u78 78) u86 86)⟩,⟨⟨Z1163,Z7248,Z1163,Z1163⟩,Z2233,Z3540,(R (R Z4871 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5066 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1271 121),Z7328,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2264,Z3645⟩,⟨⟨Z304,Z5567,Z304,Z304⟩,⟨Z1476,(R (R Z7687 u64 64) u128 128),Z1476,Z1476⟩,Z2485,(R (R (R Z3980 u14 14) u78 78) u86 86)⟩,⟨⟨(R u68 Z574 68),Z6856,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1765,(R u57 Z2927 57),(R (R Z4491 u102 102) u114 114)⟩,⟨⟨Z966,Z7048,Z966,Z966⟩,Z2052,(R (R Z3184 u54 54) u64 64),(R (R Z4781 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5156 u86 86) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1328,Z7401,Z1328,Z1328⟩,(R u109 Z2322 109),Z3726⟩,⟨⟨(R u68 Z365 68),(R Z5679 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1518,Z7735,Z1518,Z1518⟩,(R Z2581 u54 54),(R (R (R Z4026 u14 14) u78 78) u114 114)⟩,⟨⟨(R u15 Z708 15),Z6906,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u4 Z1822 4),(R u57 Z2952 57),(R Z4562 u106 106)⟩,⟨⟨(R u68 Z1008 68),Z7133,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 (R u109 Z2128 109) 121),Z3353,(R (R (R Z4824 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5253 u102 102),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u91 Z1374 91),(R (R Z7482 u64 64) u128 128),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2407,Z3789⟩,⟨⟨(R u65 Z422 65),Z5735,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u15 Z1573 15),(R (R Z7767 u64 64) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2670,(R Z4134 u86 86)⟩,⟨⟨(R u15 Z724 15),(R (R Z6945 u64 64) u128 128),(R u15 Z724 15),(R u15 Z724 15)⟩,(R u68 Z1862 68),(R u121 Z3036 121),(R Z4674 u114 114)⟩,⟨⟨Z1129,Z7195,Z1129,Z1129⟩,Z2207,Z3422,(R (R Z4856 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5362 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1405 32),Z7601,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u109 Z2439 109),Z3874⟩,⟨⟨Z493,(R Z5852 u126 126),Z493,Z493⟩,⟨(R (R u32 Z1630 32) u64 64),Z7812,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u53 Z2818 53),(R Z4230 u114 114)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z7008 u64 64) u128 128),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,Z1995,Z3093,(R (R (R Z4759 u14 14) u78 78) u86 86)⟩,⟨⟨(R (R Z1179 u85 85) u119 119),(R (R Z7256 u64 64) u128 128),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,Z2238,Z3589,(R (R (R Z4883 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5108 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R (R Z7352 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2273,Z3690⟩,⟨⟨(R Z332 u79 79),(R Z5656 u102 102),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1498 u85 85) u125 125),Z7702,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,Z2493,(R (R Z3988 u14 14) u78 78)⟩,⟨⟨(R u68 Z583 68),(R (R Z6868 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1790,(R u121 Z2933 121),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u4 Z978 4),Z7072,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2061,(R Z3234 u64 64),(R (R (R Z4787 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5173 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1334,Z7435,Z1334,Z1334⟩,(R (R u109 (R Z2342 u101 101) 109) u125 125),Z3756⟩,⟨⟨(R u68 Z372 68),(R (R Z5693 u102 102) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R Z7740 u64 64) u128 128),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126)⟩,Z2623,(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R u15 Z712 15),Z6913,(R u15 Z712 15),(R u15 Z712 15)⟩,(R u4 Z1831 4),(R u121 Z2976 121),(R Z4579 u106 106)⟩,⟨⟨(R u68 Z1015 68),Z7155,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2149,Z3373,(R (R (R Z4840 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5261,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1379 91),Z7501,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u15 Z2411 15),Z3823⟩,⟨⟨(R u65 Z430 65),(R (R Z5759 u106 106) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1597 91),Z7779,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2697 120),(R (R Z4166 u86 86) u114 114)⟩,⟨⟨(R u15 Z730 15),(R (R Z6970 u64 64) u128 128),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u53 Z1874 53),(R u121 (R u91 Z3040 91) 121),(R Z4690 u114 114)⟩,⟨⟨Z1141,Z7212,Z1141,Z1141⟩,Z2219,Z3495,(R (R (R Z4861 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5521 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1422 91),Z7649,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2459,Z3878⟩,⟨⟨(R Z541 u79 79),Z6761,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1689 65),Z7820,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2822 53),Z4258⟩,⟨⟨Z885,(R (R Z7015 u64 64) u128 128),Z885,Z885⟩,Z2003,(R Z3100 u128 128),(R (R (R Z4765 u14 14) u78 78) u86 86)⟩,⟨⟨(R u32 Z1184 32),(R (R Z7271 u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2242,Z3613,(R (R Z4888 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5133 u86 86) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1300,Z7367,Z1300,Z1300⟩,Z2278,Z3707⟩,⟨⟨(R u4 Z339 4),(R (R Z5663 u102 102) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1502 32),(R (R Z7711 u64 64) u128 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2502,(R (R Z4006 u14 14) u78 78)⟩,⟨⟨(R u68 Z590 68),Z6878,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1803,(R u121 Z2944 121),(R Z4514 u106 106)⟩,⟨⟨(R u4 Z986 4),Z7090,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u120 Z2076 120),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z4797 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5201,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1338,(R (R Z7452 u64 64) u128 128),Z1338,Z1338⟩,(R (R u109 (R Z2347 u101 101) 109) u125 125),Z3763⟩,⟨⟨(R u68 Z379 68),(R (R Z5707 u102 102) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7749,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,Z2639,(R (R (R Z4042 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z716 15),Z6923,(R u15 Z716 15),(R u15 Z716 15)⟩,(R u4 Z1838 4),(R u57 Z3002 57),(R Z4586 u106 106)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7171 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2159,Z3380,(R (R (R Z4846 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5278,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u91 Z1387 91),Z7528,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u15 Z2421 15),Z3854⟩,⟨⟨(R Z462 u14 14),Z5797,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1612 32),(R (R Z7793 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2716 u114 114),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6989,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1939,(R Z3073 u64 64),(R Z4722 u126 126)⟩,⟨⟨Z1153,Z7235,Z1153,Z1153⟩,Z2224,Z3531,(R (R (R (R Z4866 u14 14) u78 78) u106 106) u126 126)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5529 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1430 91),(R (R Z7666 u64 64) u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2467,Z3882⟩,⟨⟨(R u4 Z554 4),Z6803,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,(R (R Z7836 u64 64) u128 128),Z1712,Z1712⟩,(R u120 Z2904 120),Z4294⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z7027,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,Z2021,(R u57 (R u53 Z3110 53) 57),(R (R Z4770 u14 14) u78 78)⟩,⟨⟨(R u120 Z1218 120),(R (R Z7289 u64 64) u128 128),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2248,Z3619,(R (R (R Z4893 u14 14) u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4902 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z7304,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2258,Z3641⟩,⟨⟨(R u15 Z289 15),Z5552,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1469,(R (R Z7681 u64 64) u128 128),Z1469,Z1469⟩,Z2481,Z3939⟩,⟨⟨(R u4 Z563 4),Z6839,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z7847 u64 64) u128 128),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u57 Z2920 57),Z4410⟩,⟨⟨(R u91 Z952 91),(R (R Z7036 u64 64) u128 128),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2030,(R Z3181 u64 64),(R (R Z4777 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5141 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1317,(R (R Z7394 u64 64) u128 128),Z1317,Z1317⟩,(R Z2291 u106 106),Z3716⟩,⟨⟨(R u4 Z352 4),(R Z5673 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1511 32),(R (R Z7731 u64 64) u128 128),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4015 u14 14) u78 78)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z6900 u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1815,(R u57 Z2949 57),Z4542⟩,⟨⟨(R u68 Z1002 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u121 Z2123 121),Z3341,(R (R Z4819 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5248 u102 102) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1370 91),(R (R Z7473 u64 64) u128 128),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2365,Z3782⟩,⟨⟨(R u65 Z415 65),Z5722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1567 15),Z7760,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R (R Z2665 u113 113) u119 119),(R (R Z4047 u14 14) u78 78)⟩,⟨⟨(R u15 Z721 15),Z6937,(R u15 Z721 15),(R u15 Z721 15)⟩,(R u68 Z1857 68),(R u121 Z3027 121),(R Z4650 u114 114)⟩,⟨⟨Z1093,Z7185,Z1093,Z1093⟩,Z2194,Z3417,(R (R Z4852 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5310 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1392 91),(R (R Z7587 u64 64) u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2433,Z3866⟩,⟨⟨(R Z490 u106 106),(R Z5838 u114 114),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1623 32),Z7805,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2735 53),Z4210⟩,⟨⟨Z811,Z7004,Z811,Z811⟩,Z1982,Z3087,(R (R (R (R Z4756 u14 14) u78 78) u86 86) u102 102)⟩,⟨⟨Z1172,Z7250,Z1172,Z1172⟩,Z2235,Z3547,(R (R Z4873 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5070 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7331 u64 64) u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2266,Z3675⟩,⟨⟨(R Z328 u79 79),(R Z5570 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1485,Z7689,Z1485,Z1485⟩,Z2487,(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R u68 Z577 68),Z6860,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1782,(R u57 Z2928 57),(R Z4494 u102 102)⟩,⟨⟨Z970,(R (R Z7067 u64 64) u128 128),Z970,Z970⟩,(R Z2053 u56 56),Z3211,(R (R (R Z4782 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5158 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1330,(R (R Z7410 u64 64) u128 128),Z1330,Z1330⟩,(R u109 Z2325 109),Z3727⟩,⟨⟨(R u68 Z366 68),(R Z5688 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z7736,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,(R Z2582 u54 54),(R (R Z4029 u14 14) u78 78)⟩,⟨⟨(R u15 Z709 15),Z6907,(R u15 Z709 15),(R u15 Z709 15)⟩,(R u4 Z1825 4),(R u57 Z2953 57),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7136 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2138,Z3355,(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5255 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z1375 91),(R (R Z7485 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u15 Z2408 15),Z3801⟩,⟨⟨(R u65 Z424 65),(R Z5736 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1590 91),(R (R Z7768 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2675,(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R u15 Z725 15),(R (R Z6958 u64 64) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u68 Z1863 68),(R u121 Z3037 121),(R Z4682 u114 114)⟩,⟨⟨Z1134,Z7197,Z1134,Z1134⟩,Z2210,Z3425,(R (R (R Z4857 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5379 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1407 32),Z7615,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u109 Z2441 109),Z3875⟩,⟨⟨(R Z517 u27 27),(R (R Z6529 u64 64) u128 128),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z7814 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2819 53),Z4234⟩,⟨⟨Z864,Z7009,Z864,Z864⟩,Z1998,Z3094,(R (R (R Z4761 u14 14) u78 78) u86 86)⟩,⟨⟨(R Z1180 u119 119),Z7262,(R Z1180 u119 119),(R Z1180 u119 119)⟩,Z2239,Z3591,(R (R Z4884 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5127 u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,Z7353,Z1288,Z1288⟩,Z2274,Z3691⟩,⟨⟨(R Z333 u79 79),(R Z5658 u102 102),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z7704 u64 64) u128 128),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,Z2495,(R (R (R Z4001 u14 14) u78 78) u102 102)⟩,⟨⟨(R u68 Z586 68),Z6871,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1796,(R u121 Z2934 121),(R (R Z4507 u102 102) u126 126)⟩,⟨⟨(R u4 Z980 4),Z7077,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u120 Z2064 120),(R Z3235 u64 64),(R (R Z4788 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5176 u86 86) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1335,(R (R Z7443 u64 64) u128 128),Z1335,Z1335⟩,(R (R u109 Z2344 109) u125 125),Z3758⟩,⟨⟨(R u68 Z373 68),(R (R Z5697 u102 102) u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),Z7743,(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩,Z2634,(R (R Z4037 u14 14) u78 78)⟩,⟨⟨(R u15 Z713 15),Z6914,(R u15 Z713 15),(R u15 Z713 15)⟩,(R u4 Z1833 4),(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R Z4581 u106 106) u126 126)⟩,⟨⟨(R u68 Z1016 68),Z7160,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2151,Z3375,(R (R (R Z4842 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5266 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1381 91),Z7509,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2418,Z3830⟩,⟨⟨(R u65 Z431 65),(R Z5760 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7784,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u120 Z2699 120),(R (R Z4167 u86 86) u114 114)⟩,⟨⟨Z758,Z6978,Z758,Z758⟩,Z1925,(R u121 (R u91 Z3041 91) 121),(R Z4692 u114 114)⟩,⟨⟨Z1146,Z7223,Z1146,Z1146⟩,Z2220,Z3501,(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5522 u102 102) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1423 91),(R (R Z7651 u64 64) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2461,Z3879⟩,⟨⟨Z546,(R (R Z6763 u64 64) u128 128),Z546,Z546⟩,⟨(R u65 Z1694 65),Z7824,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u118 Z2897 118) 120),(R Z4274 u106 106)⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z7018,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,Z2008,(R Z3101 u128 128),(R (R (R (R Z4766 u14 14) u78 78) u86 86) u126 126)⟩,⟨⟨(R u32 Z1187 32),Z7275,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2243,Z3614,(R (R (R Z4889 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5135 u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1302,(R (R Z7369 u64 64) u128 128),Z1302,Z1302⟩,Z2285,Z3708⟩,⟨⟨(R u4 Z341 4),(R (R Z5665 u102 102) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1504 32),(R (R Z7717 u64 64) u128 128),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2503 u128 128),(R (R Z4007 u14 14) u78 78)⟩,⟨⟨(R u68 Z592 68),(R (R Z6880 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1805,(R (R u121 (R Z2945 u113 113) 121) u125 125),Z4520⟩,⟨⟨(R u4 Z987 4),(R (R Z7117 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2078 u102 102),(R (R Z3263 u119 119) u125 125),(R (R Z4798 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5223 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1339,Z7456,Z1339,Z1339⟩,Z2348,Z3775⟩,⟨⟨Z387,(R Z5714 u106 106),Z387,Z387⟩,⟨(R u32 Z1557 32),Z7751,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2647,(R (R (R Z4043 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z717 15),Z6925,(R u15 Z717 15),(R u15 Z717 15)⟩,(R u68 Z1848 68),(R u57 Z3010 57),(R Z4598 u114 114)⟩,⟨⟨Z1082,Z7173,Z1082,Z1082⟩,Z2161,Z3385,(R (R (R (R Z4847 u14 14) u78 78) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5283 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z1388 91),(R (R Z7530 u64 64) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u109 Z2428 109),Z3858⟩,⟨⟨Z464,(R Z5800 u126 126),Z464,Z464⟩,⟨(R u32 Z1614 32),(R (R Z7795 u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2726 53),(R Z4186 u86 86)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z6991 u64 64) u128 128),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z1942,(R Z3074 u64 64),(R Z4730 u126 126)⟩,⟨⟨Z1155,(R (R Z7237 u64 64) u128 128),Z1155,Z1155⟩,Z2225,Z3536,(R (R (R Z4867 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5530 u102 102) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1435,Z7670,Z1435,Z1435⟩,Z2469,Z3883⟩,⟨⟨(R u4 Z555 4),(R (R Z6805 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,Z7837,Z1729,Z1729⟩,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z4306 u126 126)⟩,⟨⟨Z917,Z7028,Z917,Z917⟩,(R (R Z2024 u101 101) u119 119),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4772 u14 14) u78 78) u102 102)⟩,⟨⟨(R (R Z1229 u86 86) u96 96),Z7290,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2253,Z3632,(R (R Z4895 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4903 u14 14) u78 78) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 Z1268 121),(R (R Z7306 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2259,Z3642⟩,⟨⟨(R u15 Z290 15),(R Z5557 u126 126),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1470,(R (R Z7684 u64 64) u128 128),Z1470,Z1470⟩,Z2482,(R (R (R Z3977 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z564 4),Z6845,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R Z7850 u64 64) u128 128),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,(R u57 Z2921 57),(R Z4414 u126 126)⟩,⟨⟨(R u91 Z954 91),Z7038,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2032,(R (R Z3182 u54 54) u64 64),(R (R (R Z4778 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5146 u86 86) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1326,(R (R Z7396 u64 64) u128 128),Z1326,Z1326⟩,(R Z2292 u106 106),Z3719⟩,⟨⟨(R u4 Z353 4),(R Z5677 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1513 32),(R (R Z7732 u64 64) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4016 u14 14) u78 78)⟩,⟨⟨(R u15 Z706 15),Z6901,(R u15 Z706 15),(R u15 Z706 15)⟩,Z1816,(R u57 Z2950 57),Z4552⟩,⟨⟨(R u68 Z1004 68),Z7129,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u121 Z2125 121),Z3351,(R (R Z4821 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5249 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1372 91),(R (R Z7478 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),Z3784⟩,⟨⟨(R u65 Z418 65),(R Z5723 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,(R (R Z7762 u64 64) u128 128),Z1568,Z1568⟩,Z2666,(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R u15 Z722 15),Z6939,(R u15 Z722 15),(R u15 Z722 15)⟩,(R u68 Z1859 68),(R u121 Z3028 121),Z4654⟩,⟨⟨(R Z1098 u54 54),(R (R Z7187 u64 64) u128 128),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2196,Z3418,(R (R (R Z4853 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5333,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u91 Z1393 91),Z7594,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2435,Z3868⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5841 u114 114) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z7807 u64 64) u128 128),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R (R u53 Z2736 53) u54 54),(R Z4214 u106 106)⟩,⟨⟨(R u1 Z814 1),Z7005,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1984,Z3088,(R (R (R Z4757 u14 14) u78 78) u86 86)⟩,⟨⟨(R (R Z1177 u85 85) u119 119),Z7252,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,Z2236,Z3550,(R (R (R Z4874 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5071 u86 86) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7339,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2267,Z3684⟩,⟨⟨(R Z329 u79 79),Z5571,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1495 u85 85) u125 125),Z7694,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,Z2489,(R (R Z3986 u14 14) u78 78)⟩,⟨⟨(R u68 Z580 68),(R (R Z6862 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1787,(R u57 Z2929 57),(R Z4502 u102 102)⟩,⟨⟨(R u4 Z973 4),Z7068,(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2055 u56 56),(R Z3232 u64 64),(R (R Z4783 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5163 u86 86) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1332,(R (R Z7433 u64 64) u128 128),Z1332,Z1332⟩,(R u109 Z2328 109),Z3729⟩,⟨⟨(R u68 Z367 68),(R (R Z5691 u102 102) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z7737,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,(R Z2585 u54 54),(R (R Z4030 u14 14) u78 78)⟩,⟨⟨(R u15 Z710 15),Z6908,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u4 Z1827 4),(R u57 Z2954 57),(R Z4570 u106 106)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7144 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2140,Z3357,(R (R (R Z4838 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5256 u102 102) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z1376 91),(R (R Z7487 u64 64) u128 128),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2409,Z3803⟩,⟨⟨(R u65 Z427 65),(R Z5745 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1592 91),Z7773,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2680,(R (R Z4143 u86 86) u102 102)⟩,⟨⟨(R u15 Z728 15),Z6967,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u68 Z1864 68),(R u121 (R u91 Z3038 91) 121),(R Z4683 u114 114)⟩,⟨⟨Z1135,Z7199,Z1135,Z1135⟩,Z2212,Z3460,(R (R Z4858 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5383,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1412 32),Z7620,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R Z2452 u79 79),Z3876⟩,⟨⟨(R u91 Z529 91),(R (R Z6730 u64 64) u128 128),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1659,(R (R Z7816 u64 64) u128 128),Z1659,Z1659⟩,(R u53 Z2820 53),Z4242⟩,⟨⟨Z879,Z7010,Z879,Z879⟩,Z2000,Z3098,(R (R (R (R Z4762 u14 14) u78 78) u86 86) u114 114)⟩,⟨⟨(R (R Z1181 u85 85) u119 119),(R (R Z7264 u64 64) u128 128),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,Z2240,Z3593,(R (R Z4886 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,Z7359,Z1296,Z1296⟩,Z2275,Z3692⟩,⟨⟨Z334,(R (R Z5661 u102 102) u126 126),Z334,Z334⟩,⟨Z1500,Z7707,Z1500,Z1500⟩,Z2498,(R (R (R Z4004 u14 14) u78 78) u102 102)⟩,⟨⟨(R u68 Z587 68),(R (R Z6873 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1799,(R u121 Z2937 121),(R Z4510 u102 102)⟩,⟨⟨(R u4 Z982 4),(R (R Z7081 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2065,Z3237,(R (R Z4790 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5177 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1336,Z7444,Z1336,Z1336⟩,(R (R u109 (R Z2345 u101 101) 109) u125 125),Z3759⟩,⟨⟨(R u68 Z377 68),(R (R Z5700 u102 102) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1553,Z7744,Z1553,Z1553⟩,Z2635,(R (R Z4038 u14 14) u78 78)⟩,⟨⟨(R u15 Z714 15),(R (R Z6916 u64 64) u128 128),(R u15 Z714 15),(R u15 Z714 15)⟩,(R u4 Z1836 4),(R u57 Z3000 57),(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7166 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2154,Z3376,(R (R (R (R Z4843 u14 14) u78 78) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5275 u106 106) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u91 Z1384 91),(R (R Z7511 u64 64) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u15 Z2419 15),Z3833⟩,⟨⟨Z440,(R (R Z5781 u106 106) u126 126),Z440,Z440⟩,⟨(R u32 Z1609 32),Z7788,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u120 Z2709 120),(R Z4170 u86 86)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6979,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z1935,Z3052,Z4698⟩,⟨⟨Z1150,Z7224,Z1150,Z1150⟩,Z2221,Z3505,(R (R (R Z4863 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5523 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1424 91),Z7656,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2463,Z3880⟩,⟨⟨(R u4 Z548 4),(R (R Z6778 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1700 65),(R (R Z7831 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 (R u118 Z2898 118) 120),(R Z4275 u106 106)⟩,⟨⟨(R Z914 u114 114),Z7019,(R Z914 u114 114),(R Z914 u114 114)⟩,Z2010,(R Z3103 u128 128),(R (R (R Z4767 u14 14) u78 78) u86 86)⟩,⟨⟨(R Z1205 u56 56),Z7280,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2245,Z3615,(R (R (R Z4891 u14 14) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5136 u86 86) u102 102) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1305,(R (R Z7376 u64 64) u128 128),Z1305,Z1305⟩,Z2287,Z3710⟩,⟨⟨(R u4 Z345 4),(R (R Z5667 u102 102) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1505,(R (R Z7722 u64 64) u128 128),Z1505,Z1505⟩,(R Z2504 u128 128),(R (R Z4008 u14 14) u78 78)⟩,⟨⟨Z599,(R (R Z6882 u64 64) u128 128),Z599,Z599⟩,Z1808,Z2946,Z4526⟩,⟨⟨(R u4 Z989 4),Z7120,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u57 Z2086 57),Z3331,(R (R Z4815 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5228,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1340,Z7458,Z1340,Z1340⟩,Z2359,Z3776⟩,⟨⟨(R u1 Z389 1),(R (R Z5715 u106 106) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z7753 u64 64) u128 128),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,Z2649,(R (R (R Z4044 u14 14) u78 78) u126 126)⟩,⟨⟨(R u15 Z718 15),Z6929,(R u15 Z718 15),(R u15 Z718 15)⟩,(R u68 Z1851 68),(R u57 Z3011 57),Z4602⟩,⟨⟨Z1087,Z7178,Z1087,Z1087⟩,Z2162,Z3412,(R (R (R Z4848 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5296 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u91 Z1389 91),(R (R Z7565 u64 64) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u109 Z2429 109),Z3859⟩,⟨⟨(R Z466 u14 14),Z5801,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1617 32),Z7797,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2728 53),Z4190⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z6992,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,(R Z1945 u54 54),(R Z3075 u64 64),(R (R (R Z4751 u14 14) u78 78) u86 86)⟩,⟨⟨Z1160,Z7245,Z1160,Z1160⟩,Z2228,Z3538,(R (R Z4869 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z5539,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1436,(R (R Z7672 u64 64) u128 128),Z1436,Z1436⟩,Z2472,Z3884⟩,⟨⟨(R u4 Z557 4),Z6826,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1734,(R (R Z7839 u64 64) u128 128),Z1734,Z1734⟩,(R u57 Z2914 57),(R Z4374 u102 102)⟩,⟨⟨(R Z938 u27 27),(R (R Z7030 u64 64) u128 128),(R Z938 u27 27),(R Z938 u27 27)⟩,(R (R Z2027 u101 101) u119 119),(R u57 (R u53 Z3123 53) 57),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨Z1235,(R (R Z7291 u64 64) u128 128),Z1235,Z1235⟩,Z2254,Z3633,(R (R (R Z4896 u14 14) u78 78) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19306 ok19306)
