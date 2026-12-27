import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34192 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 9371909858729212428340) (lf 15637815465) (lf 15637815465)) (node (lf 51132458688581) (lf 990910671921840216) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958091) (lf 1153040263003439142) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 9371909871923351961676) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1153029266276384782) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 1153049060572987452) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517546404981246148614) (lf 12482723845) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040857256) (lf 138554572243056) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610379350227) (lf 140750240268310) (lf 122610379350227) (lf 122610379350227)) (lf 2072701)) (node (node (lf 6375530511) (lf 16912523388) (lf 6375530511) (lf 6375530511)) (node (lf 55531042054213) (lf 17181925536) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 972880884343177276) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 11068532865974057386020) (lf 7896044233139708969014) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 114912724033677) (lf 104464343203852) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 990896383438061616) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154239499) (lf 837765197262700590) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025196665124454420) (lf 14362001492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 972865490375082004) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 8191345268403510935620) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 1135019265344110668) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 1022408384407977998) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369947) (lf 882793498230161434) (lf 8389369947) (lf 8389369947)) (lf 9445872513900345000124)) (node (node (lf 6778429477) (lf 8855355985369596788782) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821732469624815622) (lf 1022435873809694758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 999913477223727184) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 9372026953419035902006) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 1153030365653811212) (lf 16040845521) (lf 16040845521)) (node (lf 16175194343) (lf 8117414170323392626744) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 837768495797583924) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 9298140915524447191126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 7969840197942238478356) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 1153043564356943952) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698373275) (lf 1080981567373705302) (lf 14698373275) (lf 14698373275)) (node (lf 499765) (lf 1022438071625023508) (lf 499765) (lf 499765)) (node (lf 778331) (lf 1153040262198132762) (lf 778331) (lf 778331)) (lf 9445881521099734106302)) (node (node (lf 88859811120682653817520134) (lf 9298140893534214635566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 1044959920468590648) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 8191147092427720228900) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424565))) (node (node (node (lf 1187973) (lf 3408241) (lf 1187973) (lf 1187973)) (node (lf 132503030849681) (lf 119859250413626) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226405969936) (lf 972865489972428814) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074449) (lf 999903583498125372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 918834388602028086) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 138553095848026) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 999887088273571862) (lf 5973401625) (lf 5973401625)) (lf 7986667575)) (node (node (lf 12684894349) (lf 15301927012) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044462) (lf 124805576917028) (lf 139650796044462) (lf 139650796044462)) (node (lf 6241853521) (lf 882802294725836848) (lf 6241853521) (lf 6241853521)) (lf 3482023)) (node (node (lf 3825541159) (lf 8412553066105004310580) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 17181925566) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1153040262869221412) (lf 893003) (lf 893003)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 483371) (lf 9298140896832749518900) (lf 483371) (lf 483371)) (node (lf 44535388872717) (lf 140751984681048) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 7674674293757002055728) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 9298140910026889052236) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 1153042460416114702) (lf 48933972369477) (lf 48933972369477)) (node (lf 974965) (lf 999917877283504216) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 1135009369739460666) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 138001326563388) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610245066955) (lf 8117504223624242528278) (lf 122610245066955) (lf 122610245066955)) (lf 14020088513050675347516)) (node (node (lf 10805772432) (lf 17046757502) (lf 10805772432) (lf 10805772432)) (node (lf 97926681115941660810297348) (lf 846766896543399972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644037) (lf 114361961283664) (lf 134705812644037) (lf 134705812644037)) (lf 3227925))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 112162400469046) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 140748226920460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 1153029268558086192) (lf 16980517101) (lf 16980517101))) (node (node (lf 783705509597364358) (lf 963865986695086126) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 1144034160575987796) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 6936714443421567451156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 8117540278809540624454) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 125353251864660) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1044959917650018318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 140748227035162) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529118)) (node (node (lf 125906229469349) (lf 963865983540953134) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052551) (lf 1022418282294476848) (lf 14430052551) (lf 14430052551)) (node (lf 135805324288167) (lf 140751985180760) (lf 135805324288167) (lf 135805324288167)) (lf 3227943))) (node (node (node (lf 204807) (lf 3424615) (lf 204807) (lf 204807)) (node (lf 131404458745999) (lf 7896125300132025040954) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966939791) (lf 1153042460281896972) (lf 14966939791) (lf 14966939791)) (node (lf 17114718439) (lf 990896383974932536) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 98965106884660) (lf 14027071633) (lf 14027071633)) (node (lf 11437512781245968695318) (lf 131955757547606) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976533143) (lf 1153029266679037972) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 1153043564893814872) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797013) (lf 1135024762902249558) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 1022424877619511318) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 792723705108496420) (lf 69825364451415) (lf 69825364451415)) (lf 141304359002353)) (node (node (lf 100617059360931) (lf 126455514972206) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973352521) (lf 1022424880169648188) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 7674674287159932289060) (lf 132506789404873) (lf 132506789404873)) (lf 3424567))) (node (node (node (lf 1253521) (lf 3359091) (lf 1253521) (lf 1253521)) (node (lf 131953275027600) (lf 131953878499386) (lf 131953275027600) (lf 131953275027600)) (node (lf 16174948497) (lf 140748226936846) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 8560172059089269456956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 12214255621) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371981942711529554020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376776) (lf 855775198732140566) (lf 14564376776) (lf 14564376776)) (lf 16577781975)) (node (node (lf 14832279693) (lf 15435874309) (lf 14832279693) (lf 14832279693)) (node (lf 21475328056) (lf 103364831240252) (lf 21475328056) (lf 21475328056)) (node (lf 193520355475536) (lf 999895885037682736) (lf 193520355475536) (lf 193520355475536)) (lf 3178761)) (node (node (lf 7046766629) (lf 8043699249423435006004) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1022438074846249028) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 6789194543922755797030) (lf 909355) (lf 909355)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 126455917625396) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 140752723869788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 7231970450385677025328) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 8855473095452583051340) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 7969669061156398088212) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 140752253861980) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 112159112200268) (lf 1253401) (lf 1253401)) (node (lf 11585104750433446281242) (lf 846753702403866636) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9224371956933029675210) (lf 1153040261929697302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719069)) (node (node (lf 12013838499) (lf 9297969756748374245422) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1022438072698765348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 127556100817000) (lf 134705543946405) (lf 134705543946405)) (lf 3211543))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (node (lf 11142328842871013425166) (lf 117659958689846) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854107422429315212) (lf 8191147079233580695564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 1153040263674527792) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 1035923580867362862) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 16107044948) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 855780696156143636) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 1153042464174211142) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1089620) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 1022407285298987028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 1153018271965249562) (lf 139103053766861) (lf 139103053766861)) (lf 14093884496544902529118)) (node (node (lf 1026919682161262724) (lf 11677630510) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777987) (lf 1022438073504071728) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 140752387833950) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391789))) (node (node (node (lf 598033) (lf 3211625) (lf 598033) (lf 598033)) (node (lf 8781505959233624260750) (lf 1080966172667183162) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999913480043151502) (lf 720658413281001486) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 8117504242315940200504) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 1080962875541815348) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 747685509140365334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443547829)) (node (node (lf 12684845205) (lf 14630821978) (lf 12684845205) (lf 12684845205)) (node (lf 138551150198964) (lf 1022438071759241238) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967070935) (lf 990882088713158692) (lf 14967070935) (lf 14967070935)) (lf 17249059056)) (node (node (lf 6715398561535624495238) (lf 9372026949020989390894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399367) (lf 990895278759051324) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461640) (lf 7969840206738331500580) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359035))) (node (node (node (lf 1646745) (lf 3506547) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 6789194530728616263694) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 8117504244514963456060) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980840614172431630340) (lf 1144014369970962486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1153018271696814102) (lf 119311374549144) (lf 119311374549144)) (lf 1024123)) (node (node (lf 990879889287708812) (lf 1135033558995271782) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4765294659) (lf 124807858618438) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 936849888300892216) (lf 811075) (lf 811075)) (lf 3293449)) (node (node (lf 11342766245) (lf 981883680853753908) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1022435875957178438) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 8560118003799113007142) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 4094042149) (lf 138550545711156) (lf 4094042149) (lf 4094042149)) (node (lf 121510062301387) (lf 1153003977374351372) (lf 121510062301387) (lf 121510062301387)) (node (lf 925805) (lf 8191201142220318539824) (lf 925805) (lf 925805))) (node (node (lf 13758505101) (lf 138547525812229) (lf 13758505101) (lf 13758505101)) (node (lf 64325255864357) (lf 138552156323916) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 792721505279934484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 8560226106682844512324) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1035940073541779532) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 1022438071088152588) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956382669815962) (lf 1153049058022850582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224522429)) (node (node (lf 8338730055520019054755) (lf 100067235512366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 846767996055027750) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003056068993060733092) (lf 999907979665588294) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408159))) (node (node (node (lf 122887) (lf 3490145) (lf 122887) (lf 122887)) (node (lf 105015240155303) (lf 125356540198966) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415695) (lf 1153024868095590412) (lf 14027415695) (lf 14027415695)) (node (lf 7584210991) (lf 1153049059767681072) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 11678031918) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 17046683732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 7674674278363839266836) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 8191327260602071187536) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 139646903238740) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1022420479438716948) (lf 8389107771) (lf 8389107771)) (node (lf 138553297944780) (lf 1153024869035114522) (lf 138553297944780) (lf 138553297944780)) (lf 141304358887615)) (node (node (lf 56628003266595) (lf 117659421818926) (lf 56628003266595) (lf 56628003266595)) (node (lf 1646665) (lf 1022420481854636088) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 6789194542823244169252) (lf 62129454243941) (lf 62129454243941)) (lf 3408175))) (node (node (node (lf 1187975) (lf 3391851) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 8855401027962940342330) (lf 7583703087) (lf 7583703087)) (node (lf 1071978770662473870) (lf 828750301896310798) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992464) (lf 8191345261806441168952) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 104464343285782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800663)) (node (node (lf 14832607387) (lf 1144034161180262490) (lf 14832607387) (lf 14832607387)) (node (lf 140200551833775) (lf 846761398985261082) (lf 140200551833775) (lf 140200551833775)) (node (lf 139652943790294) (lf 999890387479543846) (lf 139652943790294) (lf 139652943790294)) (lf 3260675)) (node (node (lf 8486322024707295297670) (lf 8043600170231632674868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 140750105632828) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 140750240383012) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3506491))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 1080976068271833164) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 1153022669206519822) (lf 5704933395) (lf 5704933395)) (node (lf 132506789224625) (lf 1153040264479834172) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 981886982408585274) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 9372026979807314968678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 1153024868766679062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072827)) (node (node (lf 990895282853150860) (lf 16107233392) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14161600707) (lf 124809469231198) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 140749837697080) (lf 1859779) (lf 1859779)) (lf 3244301)) (node (node (lf 11879653541) (lf 1135006070466052148) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1022435876628267088) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 990896382766972966) (lf 1941707) (lf 1941707)) (lf 3211591))))) (node (node (node (node (node (lf 548871) (lf 3490125) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 8412697181293080428596) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 1022438076188426328) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 6936804530807277813808) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 8486484170782192386124) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1153030365788028942) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107209818288) (lf 972891881472720976) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782161559) (lf 12483338298) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717040857240) (lf 139654083887216) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610379350171) (lf 7969876227838769135638) (lf 122610379350171) (lf 122610379350171)) (lf 68727329366109)) (node (node (lf 157236471218198) (lf 16912449543) (lf 157236471218198) (lf 157236471218198)) (node (lf 55531042086981) (lf 1022408385884373028) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 990895282852692028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244303))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 11068532859376584917004) (lf 8855274924974350483510) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 121510062301325) (lf 936836692819181580) (lf 121510062301325) (lf 121510062301325)) (node (lf 1024109) (lf 999903582692818992) (lf 1024109) (lf 1024109))) (node (node (lf 9961448974183116652550) (lf 918829990421299246) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 1144031961552699476) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 999887088139354132) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 1153042464039993412) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 1144026464464650316) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 846754801915494414) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398294605) (lf 972865490777735194) (lf 51133398294605) (lf 51133398294605)) (lf 9445872513899808129212)) (node (node (lf 88255274414891845003001860) (lf 112161863598126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858438) (lf 1022438072832983078) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563847118798886) (lf 140751448309840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988943) (lf 1153035863212032012) (lf 14966988943) (lf 14966988943)) (node (lf 17114734831) (lf 8191201146618365050936) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 918833288956182580) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9371927891819419615318) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 8191201126827155750932) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 1153049061915164752) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868947) (lf 14362001413) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107765) (lf 140752723279892) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 8191345245313766752282) (lf 8523604055) (lf 8523604055)) (lf 9445881521099733975230)) (node (node (lf 88859811120685952419553286) (lf 8855464071760653877294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416069) (lf 140752723574840) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 1153018272636338212) (lf 132506789404901) (lf 132506789404901)) (lf 3473717))) (node (node (node (lf 1253509) (lf 3457393) (lf 1253509) (lf 1253509)) (node (lf 97318457376912) (lf 9298140900131284402234) (lf 97318457376912) (lf 97318457376912)) (node (lf 16174948557) (lf 990879888481943566) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363537) (lf 140750240579644) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 100064618512438) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 139652607492186) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1044923084547358742) (lf 5973385289) (lf 5973385289)) (lf 17114783975)) (node (node (lf 14832377997) (lf 1135032459483644004) (lf 14832377997) (lf 14832377997)) (node (lf 139650796011694) (lf 124805711134758) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585318752055656528) (lf 936845490254381104) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3514795)) (node (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1022425980218163268) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 8191345250811324891172) (lf 892971) (lf 892971)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 9371927873127721943092) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 140752723837016) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 8191183127821809025072) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 9371927886321861476428) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 1153043559927758862) (lf 46734814781461) (lf 46734814781461)) (node (lf 958563) (lf 1044953873557291096) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 1144016568389681157) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 124805308317708) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1153035863883120662) (lf 122610245066907) (lf 122610245066907)) (lf 14020088513050675216444)) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1022420480512458788) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 118760007794776) (lf 134705812644005) (lf 134705812644005)) (lf 3277077))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 11142328842871013457958) (lf 12214501430) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8117504253868195217548) (lf 8191093036038052151308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 8117459201921619902512) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 963865986829303854) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1035953265466703956) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 7674584206371291693076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 8560262136579375169606) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 125353386082388) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 140752723230734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369941) (lf 6789140494130157486106) (lf 8389369941) (lf 8389369941)) (lf 1720444884832141422)) (node (node (lf 810740302977712260) (lf 981880382318870574) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15503794375) (lf 846773493613166640) (lf 15503794375) (lf 15503794375)) (node (lf 128108608413863) (lf 999920074293493852) (lf 128108608413863) (lf 128108608413863)) (lf 3309863))) (node (node (node (lf 204805) (lf 3457383) (lf 204805) (lf 204805)) (node (lf 8781505959783715651750) (lf 8855355991966666555450) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907023) (lf 1153043559793541132) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 140750240546872) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 963869285229969460) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 9298239994716249522262) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068439) (lf 1153040261795479572) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852433461) (lf 1153049062452035672) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805797005) (lf 1144031962022789206) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021045) (lf 1022425977131155478) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087639) (lf 828752502127525924) (lf 6376087639) (lf 6376087639)) (lf 141304291885296)) (node (node (lf 127005338427555) (lf 9298194936729743179822) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047094345) (lf 891816086956720188) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 1153022670682914852) (lf 132506789404841) (lf 132506789404841)) (lf 3473719))) (node (node (node (lf 1384593) (lf 3391859) (lf 1384593) (lf 1384593)) (node (lf 1080961229026295952) (lf 9298239979323086733370) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579145) (lf 6789140487533087719438) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1153029269363392572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 131956697071716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374549144) (lf 1153012774138593302) (lf 119311374549144) (lf 119311374549144)) (lf 16577781943)) (node (node (lf 14832607381) (lf 15436128358) (lf 14832607381) (lf 14832607381)) (node (lf 21475328048) (lf 124807187529788) (lf 21475328048) (lf 21475328048)) (node (lf 193520355442768) (lf 140749300826160) (lf 193520355442768) (lf 193520355442768)) (lf 3211529)) (node (node (lf 3825606697) (lf 8855355988668131672116) (lf 3825606697) (lf 3825606697)) (node (lf 1679563) (lf 1022439174357893188) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 8560081975002093977638) (lf 811083) (lf 811083)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 9371981916323250487348) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 140753059471464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194661) (lf 7674692308155511570480) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167489035) (lf 3473791) (lf 5167489035) (lf 5167489035)) (node (lf 33538930286629) (lf 126457528238156) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 1153003977911222292) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 140752388079710) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 112159246417996) (lf 1677910037) (lf 1677910037)) (node (lf 11585104750433446215706) (lf 1022420478901846028) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9224371956933029675162) (lf 8191345243114743496726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719037)) (node (node (lf 11476983971) (lf 9371756733043346669614) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1044959919126413348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 17181425824) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277079))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (node (lf 97318524510375) (lf 9298122883533751631926) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 1153018271025725452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8191345257408394657840) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1080959577006932014) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 1135039055815114836) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1153018271562596372) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1153043563685855302) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 688135) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1022408384810631188) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 6936804518712649908250) (lf 14832853197) (lf 14832853197)) (lf 141304358953183)) (node (node (lf 1026919682362613892) (lf 1135002771931168814) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023044291) (lf 140752723509296) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 140753058922600) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440941))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 12482936890) (lf 1450033) (lf 1450033)) (node (lf 1071971074081079438) (lf 1153003977508569102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958063) (lf 1153035866164822072) (lf 1958063) (lf 1958063))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 9372081014206750490710) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 792721505414152214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 138554908639412)) (node (node (lf 14832328853) (lf 14630838362) (lf 14832328853) (lf 14832328853)) (node (lf 105015911309487) (lf 1022439171270885398) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612375) (lf 999889287967916068) (lf 140202699612375) (lf 140202699612375)) (lf 17249042672)) (node (node (lf 8486285992611741450374) (lf 138550143057966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1022438074309378108) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461608) (lf 8117414159328276348964) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391803))) (node (node (node (lf 1646761) (lf 3539315) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 9372080998813587701818) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 855780695753490446) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 1153035866433257532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 918836587491065914) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 9372081021903331885156) (lf 3825655861) (lf 3825655861)) (node (lf 14564262040) (lf 6936804516513626652694) (lf 14564262040) (lf 14564262040)) (lf 1040507)) (node (node (lf 990895282853200020) (lf 16107044869) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13356277955) (lf 124808529707088) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 972878685319921720) (lf 811043) (lf 811043)) (lf 3326217)) (node (node (lf 11879653543) (lf 1026919677798547508) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 1022438074980466758) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 1153022670817132582) (lf 1958125) (lf 1958125)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 3288637453) (lf 139650057355316) (lf 3288637453) (lf 3288637453)) (node (lf 114912724082829) (lf 720660612170072076) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 1153024870511509552) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 810743599364210734) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661720085) (lf 139651667968076) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726246480931749908) (lf 828750302298963988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 1153035866970128452) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1080976069815566412) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 140752723214348) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 738678310154043418) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 1351717) (lf 8855274920576303972398) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 1022424878693253158) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 140750777221190) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490079))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 126456051843126) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 140750240186380) (lf 14966988999) (lf 14966988999)) (node (lf 8523735143) (lf 855787295641927736) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 11677319175) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 1144052852273938516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 7969822183543728963604) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 8560262142076933308496) (lf 1728691) (lf 1728691))) (node (node (lf 14698111123) (lf 981902375571374166) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 1022424877485293588) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 972881983452151834) (lf 1826911) (lf 1826911)) (lf 141304358756543)) (node (node (lf 56628540203047) (lf 9298122879135705120814) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1022424879901212728) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 6936768495413189017636) (lf 62129454243881) (lf 62129454243881)) (lf 3457327))) (node (node (node (lf 1253511) (lf 3457387) (lf 1253511) (lf 1253511)) (node (lf 401449) (lf 117660227125306) (lf 401449) (lf 401449)) (node (lf 1712209) (lf 846764700405825550) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 1153042463234687032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 882793497961725974) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 105015844192430) (lf 124807321698330) (lf 105015844192430) (lf 105015844192430)) (node (lf 6376104025) (lf 828759099197292592) (lf 6376104025) (lf 6376104025)) (lf 3293443)) (node (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 140752723607612) (lf 15638012101) (lf 15638012101)) (node (lf 1080992018976014504) (lf 8117450188125295378468) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3522875))) (node (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (node (lf 3691405347) (lf 13690896460) (lf 3691405347) (lf 3691405347)) (node (lf 6107619411) (lf 1153024868229808142) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 8191345264005464424508) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5838675991) (lf 1035930177937129530) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974313) (lf 138553901154406) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357895706) (lf 972881983183716374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2089211)) (node (node (lf 1812127759) (lf 1135039056553410672) (lf 1812127759) (lf 1812127759)) (node (lf 14161633475) (lf 138003608764510) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 104466222415932) (lf 1859747) (lf 1859747)) (lf 3260685)) (node (node (lf 12416524453) (lf 1144013269855010868) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1022438075651555408) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 140750240399398) (lf 1941675) (lf 1941675)) (lf 3293511))))) (node (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 8855419039062914973748) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 1022439175700070488) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859787) (lf 855785096081768496) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3473789) (lf 10403045515) (lf 10403045515)) (node (lf 12550856883) (lf 8855419052257054507084) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8117504219226196017166) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464106941382832) (lf 140751448555600) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782145171) (lf 12482723847) (lf 118209782145171) (lf 118209782145171)) (node (lf 833265998702641304) (lf 9372081028500401651824) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510733439131) (lf 8117459187627968741398) (lf 121510733439131) (lf 121510733439131)) (lf 68727329235005)) (node (node (lf 157236471218190) (lf 16912539772) (lf 157236471218190) (lf 157236471218190)) (node (lf 97926090784102505085681668) (lf 1022413883442593828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 999902482107449404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865974057385996) (lf 102266795671606) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 130306155323533) (lf 990879888347725836) (lf 130306155323533) (lf 130306155323533)) (node (lf 893005) (lf 140750240481328) (lf 893005) (lf 893005))) (node (node (lf 11745239183) (lf 95666437783598) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740181) (lf 14630469716) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 140748226986004) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 1153049061109858372) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 117656804573268) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 1022424877082640398) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605909) (lf 990879889287249946) (lf 68725718605909) (lf 68725718605909)) (lf 9335178535360133824700)) (node (node (lf 99517145063587) (lf 9298077843139431333934) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504384708614) (lf 1044959919260631078) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563297027211302) (lf 990910676015480920) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 105015105904783) (lf 139650191573046) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040730767) (lf 1153040261258608652) (lf 16040730767) (lf 16040730767)) (node (lf 1974511) (lf 1153024871048380472) (lf 1974511) (lf 1974511))) (node (node (lf 14026940557) (lf 918833289090400308) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 125358687682646) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1153024868632461332) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 8191345279398627213400) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868939) (lf 14362386518) (lf 120409073868939) (lf 120409073868939)) (node (lf 1024061) (lf 124805308399638) (lf 1024061) (lf 1024061)) (node (lf 778327) (lf 1153042461221421082) (lf 778327) (lf 778327)) (lf 9445881521099197104318)) (node (node (lf 127005338443943) (lf 125356003328046) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 104466221916220) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659657) (lf 6936804524210208047140) (lf 128108608659657) (lf 128108608659657)) (lf 3522869))) (node (node (node (lf 1384581) (lf 3482023) (lf 1384581) (lf 1384581)) (node (lf 131953275027624) (lf 125356808634426) (lf 131953275027624) (lf 131953275027624)) (node (lf 14027432081) (lf 999887087736700942) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363505) (lf 8117450201319434911804) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 981884783385329718) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 9372081016405773746266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 140748227002390) (lf 5973385241) (lf 5973385241)) (lf 17114783959)) (node (node (lf 14832607393) (lf 1144039658604183652) (lf 14832607393) (lf 14832607393)) (node (lf 4094107697) (lf 124806382223408) (lf 4094107697) (lf 4094107697)) (node (lf 1585318752055656528) (lf 972874287273410608) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3547567)) (node (node (lf 3288670245) (lf 9297996781644673400884) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1022431477776384068) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 1153042461892509732) (lf 909411) (lf 909411)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 125356405981236) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 1022439175968505948) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 8560118009296671146032) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 8855464088253328293964) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 1153049057485979662) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 140751985426520) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 1144016568860000314) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 33539064487963) (lf 1022407284762116108) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245001371) (lf 8117540252421261557782) (lf 122610245001371) (lf 122610245001371)) (lf 14020088513050138345532)) (node (node (lf 11208532131) (lf 810743596075876398) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 1022424878559035428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 120959031050332) (lf 128108474179749) (lf 128108474179749)) (lf 3326229))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 91277957880799342247591950) (lf 1135007169977679926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707800064226900869260) (lf 1153011673955860492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1153030368069730352) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 981880385338818606) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 15301640276) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 6789194534027151147028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 1153040265150922822) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 126452897726548) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 140754333843470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369933) (lf 6789194537325686030362) (lf 8389369933) (lf 8389369933)) (lf 1720444884832141406)) (node (node (lf 1026913085091496068) (lf 1026916379263664174) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023060679) (lf 1022420481317765168) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 140752253616220) (lf 135805189808295) (lf 135805189808295)) (lf 3326247))) (node (node (node (lf 204817) (lf 3539303) (lf 204817) (lf 204817)) (node (lf 8781442908838841073806) (lf 112162668904506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845455) (lf 720657313769357326) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 7969876246530466807864) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 981883683739484212) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 9372026971011221946454) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 1153042460818767892) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 1153043565162250332) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894363) (lf 1035947770123173978) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 972859989528608790) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 846766900637040676) (lf 8523604059) (lf 8523604059)) (lf 17249059068)) (node (node (lf 127005875298467) (lf 131953073193006) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159881) (lf 936852083230507068) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 7231970443788607258660) (lf 132506789388489) (lf 132506789388489)) (lf 3522871))) (node (node (node (lf 1646737) (lf 3424627) (lf 1646737) (lf 1646737)) (node (lf 131953274978448) (lf 9372026955618059157562) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178579089) (lf 1153011674090078222) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 1153030368875036732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182836929063844724740) (lf 12214255623) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 9372026978707803340900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376728) (lf 6789194535126662774806) (lf 14564376728) (lf 14564376728)) (lf 16577650871)) (node (node (lf 14832607373) (lf 15435874311) (lf 14832607373) (lf 14832607373)) (node (lf 21475295280) (lf 15235268768) (lf 21475295280) (lf 21475295280)) (node (lf 827491) (lf 846777895753318456) (lf 827491) (lf 827491)) (lf 3227913)) (node (node (lf 7046832169) (lf 112162266251316) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1044959921273897028) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 1153018272770555942) (lf 811051) (lf 811051)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 131953475846196) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 720657313635139596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389533805) (lf 7969840213335401267248) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 131955086458956) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 720660612706942996) (lf 64327135043605) (lf 64327135043605)) (node (lf 974899) (lf 1153030369411907652) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 963882479503720524) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 124807321583628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029609626) (lf 1153042460952985622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224653533)) (node (node (lf 12013854883) (lf 819750795330633774) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 140752723410980) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 999906880153960516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293463))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (node (lf 105015240155307) (lf 119858981978166) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027415751) (lf 7231952416195958210572) (lf 14027415751) (lf 14027415751)) (node (lf 7584211047) (lf 1153042462697816112) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 1080959577141149742) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 1144046255204073556) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 855785094202720276) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1153049061244076102) (lf 2056371) (lf 2056371))) (node (node (lf 6107127819) (lf 1106004) (lf 6107127819) (lf 6107127819)) (node (lf 4094124085) (lf 1022418280415428628) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 8117396139432208695322) (lf 16980353243) (lf 16980353243)) (lf 141304358953151)) (node (node (lf 1368103) (lf 8043744282121173909550) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 140754334122032) (lf 15503909063) (lf 15503909063)) (node (lf 9076870067985174806694) (lf 6789149506826970382372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457325))) (node (node (node (lf 598041) (lf 3342697) (lf 598041) (lf 598041)) (node (lf 401455) (lf 1135009369000935482) (lf 401455) (lf 401455)) (node (lf 1071978771065159822) (lf 720660612304289806) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1974385) (lf 8117540271112959230008) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 12080021509) (lf 3422773267) (lf 3422773267)) (node (lf 135802505339063) (lf 125358956118106) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 828750302433181718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023543)) (node (node (lf 12684845197) (lf 1135026961925505114) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866551) (lf 140752723296278) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587355) (lf 140748495519780) (lf 17114587355) (lf 17114587355)) (lf 3162371)) (node (node (lf 8486322021408760414342) (lf 139649654702126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012103) (lf 999902478013808700) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 8191201135623248773156) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440955))) (node (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 981896874993287244) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1153018271159943182) (lf 6107603027) (lf 6107603027)) (node (lf 141303419314385) (lf 8117540273311982485564) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 918836587625283642) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 131956831289446) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 8117396137233185439766) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 990895282853200012) (lf 16107217008) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13624713411) (lf 124809066578008) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 990893083829436472) (lf 1876195) (lf 1876195)) (lf 3178765)) (node (node (lf 12416524455) (lf 1080962874132299828) (lf 12416524455) (lf 12416524455)) (node (lf 1794251) (lf 1022439174492110918) (lf 1794251) (lf 1794251)) (node (lf 1941731) (lf 8560136018197622521894) (lf 1941731) (lf 1941731)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 4094042125) (lf 9372080995515052818484) (lf 4094042125) (lf 4094042125)) (node (lf 121510062301381) (lf 792721504743063564) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 936853187909517360) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 810743599498428462) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 981902372551442516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 846764700808478740) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 8560262135479863541828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 13691297868) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648939) (lf 1022398488803180558) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 828750302701617178) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345131228)) (node (node (lf 6778298403) (lf 102266258800686) (lf 6778298403) (lf 6778298403)) (node (lf 12027664485213765386246) (lf 1022425978204897318) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 972891879459455056) (lf 1892455) (lf 1892455)) (lf 3522847))) (node (node (node (lf 319495) (lf 3375461) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 9298194941127789690934) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730823) (lf 8117450174931155845132) (lf 16040730823) (lf 16040730823)) (node (lf 7449927727) (lf 7674692312553558081592) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 1135002772669693998) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 8855419057754612645974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 8117396136133673811988) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 1153040265822011472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627467) (lf 1026938371845161046) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1022431474555158548) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087639) (lf 140750240301082) (lf 6376087639) (lf 6376087639)) (lf 140204310257855)) (node (node (lf 88858040197222780681601030) (lf 8855419035764380090414) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 1022435875017654328) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 855780697229885476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506479))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 925745) (lf 9298122885732774887482) (lf 925745) (lf 925745)) (node (lf 7583965261) (lf 104464343220238) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510795824) (lf 1153043562746331192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 1135006071204577332) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9298239996915272777818) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 972865490509299734) (lf 5973401685) (lf 5973401685)) (lf 7986798679)) (node (node (lf 12684894357) (lf 15301910628) (lf 12684894357) (lf 12684894357)) (node (lf 1144019321196298414) (lf 1022424877887946778) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6376104017) (lf 846773497706807344) (lf 6376104017) (lf 6376104017)) (lf 3416479)) (node (node (lf 2751782949) (lf 837768492375031860) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 140754334220348) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1153030367264423972) (lf 909421) (lf 909421)) (lf 3350935))) (node (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 1135019264605585484) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 972881982646845454) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014928) (lf 1153042463503122492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838659603) (lf 1080966174076698682) (lf 5838659603) (lf 5838659603)) (node (lf 101717107974297) (lf 139653412798566) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584816600607743361050) (lf 990896381693231126) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2056411)) (node (node (lf 6375563287) (lf 1144046255673950320) (lf 6375563287) (lf 6375563287)) (node (lf 8338874188302428700867) (lf 127558583844968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 882808891795603516) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 15637749925) (lf 117659824472116) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1044959922079203408) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 1153029267886997542) (lf 1958115) (lf 1958115)) (lf 3342663))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 385067) (lf 119858847760436) (lf 385067) (lf 385067)) (node (lf 51132727140421) (lf 1044959922616074328) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 7231952435987167510576) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 12282388643) (lf 119860458373196) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 1153040261392826382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445818463007429755056) (lf 990910678028746840) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 819738705199775878) (lf 12483354682) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717040758936) (lf 139654889193596) (lf 101717040758936) (lf 101717040758936)) (node (lf 121510733373595) (lf 1153030366324899862) (lf 121510733373595) (lf 121510733373595)) (lf 14020088513050675347548)) (node (node (lf 157236471185422) (lf 17046741118) (lf 157236471185422) (lf 157236471185422)) (node (lf 97926681079912863791333380) (lf 1022418281489170468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 140750106132540) (lf 130307766132933) (lf 130307766132933)) (lf 3195157))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 8043699250522946633782) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 999887087602483212) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 8117450194722365145136) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 95666572001326) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 1135026961187029076) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 6493992585651732906004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 8117504250012521594950) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 119855827861588) (lf 10805780629) (lf 10805780629)) (node (lf 102816351084699) (lf 1022435872199081998) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 999887088542007322) (lf 68725718605901) (lf 68725718605901)) (lf 2089087)) (node (node (lf 125906229436579) (lf 9371864819434403758126) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512067) (lf 140752723427366) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288199) (lf 999917875270238296) (lf 135805324288199) (lf 135805324288199)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 9372080996614564446262) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966939847) (lf 8191345237617185357836) (lf 14966939847) (lf 14966939847)) (node (lf 16175194287) (lf 972881985465417784) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879587985) (lf 98961684070407) (lf 11879587985) (lf 11879587985)) (node (lf 11437512781245968695334) (lf 126458199326806) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804653068487) (lf 140750240251924) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564565) (lf 1153042465382170712) (lf 7852564565) (lf 7852564565))) (node (node (lf 981886983751221386) (lf 14362402902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107765) (lf 846759199962005526) (lf 8389107765) (lf 8389107765)) (node (lf 1040479) (lf 1153043560733065242) (lf 1040479) (lf 1040479)) (lf 9408965512754617893054)) (node (node (lf 127005875314855) (lf 8855473078959908634670) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028805) (lf 882808887701962812) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 7231952429390097743908) (lf 128108608659625) (lf 128108608659625)) (lf 3408183))) (node (node (node (lf 1646725) (lf 3506545) (lf 1646725) (lf 1646725)) (node (lf 1080961229026295952) (lf 126456320278586) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948553) (lf 1044923084010487822) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 8191237177614407335996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 1080963975053443126) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 6789140491931134230550) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114783927)) (node (node (lf 12684796045) (lf 1080990363466727526) (lf 12684796045) (lf 12684796045)) (node (lf 175925887434800) (lf 124806919094328) (lf 175925887434800) (lf 175925887434800)) (node (lf 193520355475544) (lf 990888685782925360) (lf 193520355475544) (lf 193520355475544)) (lf 3383707)) (node (node (lf 3825541157) (lf 9371783757939645825076) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1022435875822960708) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 1153049058962374692) (lf 909387) (lf 909387)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 9371972909123995729972) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 1044959922884509788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023323630321834) (lf 1153022671488221232) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 125358016593996) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 720658413683654676) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 999920076306759772) (lf 958515) (lf 958515))) (node (node (lf 963870385950048390) (lf 1144016568389681159) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281258) (lf 1022413881831981068) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 120410684874907) (lf 8191327228716233981974) (lf 120410684874907) (lf 120410684874907)) (lf 114852565098911132447113276)) (node (node (lf 11476967587) (lf 98967723868206) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1022435873675477028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 122058542678110) (lf 130307497435301) (lf 130307497435301)) (lf 3162391))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013457934) (lf 8043744286519220420662) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898132620) (lf 7231916387398939181068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1153035865627951152) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 1035923580733145134) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 15435874388) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 6936768486617095995412) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 8191345269503022563398) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 131950455947348) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 124805308383252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718556749) (lf 855780696558796826) (lf 68725718556749) (lf 68725718556749)) (lf 1720444884832075870)) (node (node (lf 8412526037914533249156) (lf 1080959575597416494) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036163) (lf 1022424879364341808) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394310) (lf 1044957170078908510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375405))) (node (node (node (lf 335889) (lf 3178857) (lf 335889) (lf 335889)) (node (lf 8781505959783715651726) (lf 981886979388637242) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 1153002877996924942) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2089199) (lf 8117450199120411656248) (lf 2089199) (lf 2089199))) (node (node (lf 1543675923) (lf 981883683873701940) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 138552827412566) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 720660612841160726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 1153049062854688862) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832378011) (lf 1080983766396960858) (lf 14832378011) (lf 14832378011)) (node (lf 16980091061) (lf 1022435872735952918) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 972867690203643940) (lf 8523604055) (lf 8523604055)) (lf 141304291885296)) (node (node (lf 127005875364007) (lf 9298239972726016966702) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 972880880249536572) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 7674692301558441803812) (lf 132506789388457) (lf 132506789388457)) (lf 3309881))) (node (node (node (lf 1384601) (lf 3473779) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 1153012773601722382) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419347153) (lf 7969930291925018607676) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981044251920580612) (lf 12214919222) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 138553766936676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374549144) (lf 855780696290361366) (lf 119311374549144) (lf 119311374549144)) (lf 1144050110474928310)) (node (node (lf 846764701211852940) (lf 15436144742) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1597507) (lf 124807724400708) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 104465953980472) (lf 843875) (lf 843875)) (lf 3260681)) (node (node (lf 7046897705) (lf 9371864822732938641460) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 140752723673156) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 7231952430489609371686) (lf 614443) (lf 614443)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 9372026952319524274228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 720658413146783756) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 8117414165925346115632) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 9372026965513663807564) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 738678309751390228) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 7969930296323065118788) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 981896878013235276) (lf 5972893719) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 1022424876948422668) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 1153043560464629782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304224653501)) (node (node (lf 12013887651) (lf 8855256906177794457646) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1022418281623388198) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 140750643003460) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359007))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 97318524510351) (lf 9298140897932261146678) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966989003) (lf 8191201122429109239820) (lf 14966989003) (lf 14966989003)) (node (lf 8523751535) (lf 1153043562209460272) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 11677319173) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 16912449620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 7231952420594004721684) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 8117540284307098763344) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 138547525812308) (lf 6107389979) (lf 6107389979)) (node (lf 499771) (lf 846758100450377748) (lf 499771) (lf 499771)) (node (lf 16980353229) (lf 1153022670011826202) (lf 16980353229) (lf 16980353229)) (lf 141304358887647)) (node (node (lf 56628003282983) (lf 8855401021365870575662) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 846777891659677752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1153012775078117412) (lf 1908841) (lf 1908841)) (lf 3359023))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703087) (lf 1144016568389894202) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065127054) (lf 792721504877281294) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129454063665) (lf 1153040264211398712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 9371972930014716657754) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 846764700942696470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800679)) (node (node (lf 14832328845) (lf 1144034161046044762) (lf 14832328845) (lf 14832328845)) (node (lf 140200551866543) (lf 124805308432410) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587351) (lf 846768000148668454) (lf 17114587351) (lf 17114587351)) (lf 3195139)) (node (node (lf 8486322024707362447494) (lf 9372080992216517935150) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027399365) (lf 1044938474623098940) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 1153024869706203172) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473723))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 1026932871938080844) (lf 3557187603) (lf 3557187603)) (node (lf 5704933443) (lf 6936804512115580141582) (lf 5704933443) (lf 5704933443)) (node (lf 141303419314353) (lf 8191327249606954909756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147957909) (lf 102263641767994) (lf 12147957909) (lf 12147957909)) (node (lf 3825639465) (lf 9298240003512342544486) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961290) (lf 1153022669743390742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1007675)) (node (node (lf 990895282450497676) (lf 16107044871) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161584323) (lf 124809335013468) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 999900283084193848) (lf 1892579) (lf 1892579)) (lf 3195149)) (node (node (lf 15637749927) (lf 12080283700) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 140752723689542) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 1153024869840420902) (lf 2056429) (lf 2056429)) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 4093943821) (lf 837769591886659638) (lf 4093943821) (lf 4093943821)) (node (lf 130306155323589) (lf 846764700271607820) (lf 130306155323589) (lf 130306155323589)) (node (lf 893029) (lf 972881984928546864) (lf 893029) (lf 893029))) (node (node (lf 3154255887) (lf 819750798753185838) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1080981565829988436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 936836693356052500) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 1153040265016705092) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 13691314252) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 124805308334094) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 104464343318554) (lf 6241869901) (lf 6241869901)) (lf 9445872513900345131196)) (node (node (lf 55528894308389) (lf 8043699246124900122670) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736542807803314182) (lf 1022431475763118118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 990906277968969808) (lf 57731273252903) (lf 57731273252903)) (lf 3178789))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 131404458762415) (lf 131953610063926) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027382927) (lf 1153029266142167052) (lf 14027382927) (lf 14027382927)) (node (lf 8523735087) (lf 7969840217733447778360) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 1144009971790233646) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 7674692292762348781588) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1153042464845299792) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 1035945571099918422) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 1022435872601735188) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 1153035864151556122) (lf 8523604059) (lf 8523604059)) (lf 9445881521099734106334)) (node (node (lf 88859811084653856798556166) (lf 119858445107246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1022438074040942648) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 7231916400593078714404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375413))) (node (node (node (lf 1646727) (lf 3375473) (lf 1646727) (lf 1646727)) (node (lf 132503030849705) (lf 9371909862027747311674) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436448785) (lf 882793497424855054) (lf 5436448785) (lf 5436448785)) (node (lf 13577312604388730732592) (lf 882809993186279484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403111059) (lf 1144013270325116980) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 9372026973210245202010) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 990879889018814486) (lf 5973401673) (lf 5973401673)) (lf 7986798647)) (node (node (lf 14832378005) (lf 15301640199) (lf 14832378005) (lf 14832378005)) (node (lf 139650796044470) (lf 1022438072027676698) (lf 139650796044470) (lf 139650796044470)) (node (lf 6376071249) (lf 104465417109552) (lf 6376071249) (lf 6376071249)) (lf 3449251)) (node (node (lf 3288670247) (lf 7896044232040197341236) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 124807724646468) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 8117540260117842952228) (lf 893027) (lf 893027)) (lf 3375425))) (node (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 117661435084876) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 140750240202766) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 1153043563014766652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5838921751) (lf 1080966174210916410) (lf 5838921751) (lf 5838921751)) (node (lf 833265998702641304) (lf 9372081023002843512934) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 999903580947988502) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056379)) (node (node (lf 6375563279) (lf 16912449541) (lf 6375563279) (lf 6375563279)) (node (lf 1613893) (lf 17181728928) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 936852087324147772) (lf 57731139018789) (lf 57731139018789)) (lf 3162383)) (node (node (lf 12416589993) (lf 9298122882434240004148) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 140752723771472) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 8117504232420335550502) (lf 2056431) (lf 2056431)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p34192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8442f87bb045a263c1238fb29f4b17e41f583f31f493ece37f860f08a6184422d8f9584ba1972779c6d70b3a18dc37981b511b63e5413786af0d763bcc142828d00de01cc4ed81071f661d7c448872a9f6715bc3e488490596169407f839713fa3e8e27984d49f2b1b5c2b786370de61bfc0da8f8706520cc4199872b111622443b3875f10fa21242d185b70b7228342ba8f951f4628627cac5750c2a1c343848f950c5e05044f68527140d3ec6317860e9f0f18dc3798205041e263c12b8f870e553eb62ba8fa38d9a18b42ca4231841e093a116c1c5036a081c12b865d045a116c04e8452838b071450c862304613e3e7c5888a846317cc2fe823103ee07c40e28a191f2a193c50d8f8f0de218cc395888b0ece21f47cbc3450e113e5635f86c10b2a28320e2c231038a193c50d8f8f8dae1b6c50881c713b507167d18645142a1bcc11881f103ee3e5c506861f0c660974395888b11261d9c3b0885f0f76196c7c785b9131e07145084f9190ee21227c7c633036a17fe1038f8e84633e541188fa286070c0c2f842318bfe281c37a8f91036a3eb47d8853b0c9619145088a1504b215bc31986010e56222c44888930ece1d7c3b0885f10921eec2d2822b04620e5c2f1809d08a2116c32e4fb19f223eb40da8645142a18cc12b872911261d843dd820704553ebe061826a9f5b1b5c36d8a11039a276a7c3cf8704553eae2f8882910ca216a7d4c8930ec21eec12a822a8bff17fc3258a109f4f09e41874fa5871a165a7d0c20b04f20c5a7cfc8db099e1364780c125020d17fe2ff86d71f4517fe7d08f9f143216747c8818d0caa3e942ff86bf0d823c045064fa59f3e2864378863310fa1d9c445864f0e56286a7cac653131d17fe2ce8f9f14323e5429d86150caa15bc7c8818d0c6606d42ff8f01141a16e42d188470ece20f442f8fa68bff185437886010bfe1a947d24f018bfa17cc7804f958ade18cc0da8fa9141a3e542db85a310921d7c44887291f453ea67cf8a190c8a285430a856f0c6606d42dc86c10b46211c3b3883d10be21f47d3c5830c2a1bc431987090432196a7cac645142a3e7c50c8f91031a17f42f98f950b293e96288851b0e0d3e564fb8f951f47193c50d4f958d7e18543788f950eba21fc29587069f3f15bc7c8818d0c6606d47cf85a30b6e3e5c50685b91f413e5e2fe85f31f2d3e7e423876713ee3e7c7d0c64514291ca637987289f3f19542ce85fd0be63e847cf8a0d1e031654780859a9f3f217c41e856f0c6618042f986c71f3d3e8642f883d0ade18cc30085f30d7e1b345068f9f8b72184c2c0837f070627b4298842908b619627cecef113ed3e6e4fb852913d93e6623a89f69f2b1b5c37986331f293e5e36685949f2b223c3944f9382620c227c8c65311b6192c0e94f8f84b208aa7c6c8231f17223443e4f8990ca1eea7c3c7bb10ca224a7c2c0d701f13e0e42e876e9f030a2435e80e305d13dfe01981f1031a06ba160c2d305fd0ade15b86a705813df602281f3047207427bdc2d5060d036e06e80db0d793de613f83289eef041c37681089da71bac76944b7895e12dc35e4f75806204a403a4f73831a06b2785c33f1e15111e2238f71076e10ec1b984289ee30f3c1e884289edf192c7b6c3eb0c1d3dae02281f500e93da61ad865106bd3d9e1f7860e9ecb131c26086bc9ec719d42374f61808e0f5403a4f5f9b66195c6d14f5d9b5e1cec6d94f5b994a1cec6514f599ad21cec6b54f578dfe0d7a7aac5770df61b8c35e4f538292053415f4f5182b6058415f47a190f61e827a5c0451e953d360f88f4c9e9f04b40c44f4d808a06340ea4f4b83aa003403a47f790f21fda7a4c6f10fa21f643b3876310fa20ac27c84fb0d1a17843874f478d3613f27a2c6f90c5a1b3438f4f438de61b6c3984f4187be01d22efc5df0e1e21f43b387d110d20c3c2f6869c8bbf177c2f1869d061e3cfe43688770fa93cf623984dd094d3cee32984589e7322343e84f37911a20c279ac75d111d3b5676a85189e0f15b4364861f1e0d3cce17983689e6309fc15f4f2f904611d41c187671016125a796c4dd0ac5164e2ba85929e570cac19686a70bf61c92794c6ed0d793c9e12982209e4b1bf41f785169e470d1473f4f218dfa3bea78fc6f90c620fbc39286a50a2d1fa644b836b0ecb1d943f44f1d826e0c5a78dcee910613c6607f81829e2f1bf423e855107ea144278ac6fd08fa15441fa85189e271b1431183470e113c463798f109e171bcc785876710fa3c143e9875d111e3c46396872f0d1217743844f0586221a3c7824f0f911e3c3644087d29e171bcc3e8888b06221a543964f0984e60c3a783c1a10b093c1618985e30e113c0e43e876711161cb2780c3db0bb13bfe3798823104a1d9c3ae887d111e1c1c2ee87289dfb04dc10584f90d360c5a77cc6f30e5a223c3ae882507ca189477c869709ed3bee1fa847d0a313be6379863f040e1cac77bc5f11deb223c181c88110b10c06181806f06013bce142828b03a93bc637a84750a4a13da777c6f5026e0c4a776c2550c7e0d9c3958eeb8fbe3ba6446888a9dcf188c772c3450e193b8e36d872c9dc31b6c76fc82b0e5a3b763b188949db7145c35d832e9db314a424b4ed78a2e3b56241848500493b4e2bb864d039e16d2768c6e70e8d174e034806f04d917462e880730ba5) (ReplayFast.packedGroup 6 0x27dc3b386c3200940367e58a18a0171bfc10783570ca20ca43578746a01313fc508847b0b621ba44fe50078fbe0daa802c87d0e0d3fae44688229f0f1bd427d84f90bce3e1a7efc75d104a3e6427c4c0d84d21cba3cbc6ff042a051419745c58f2e1bfc1a685c5140e14d40a085130a2a1a942fc87248b8b1e5c7f582690dea30344f683e51bc617147f5879704d2208c41287670eba20c44478fdf142a11742b44fdf8e92286c771872d1fd21cbc31f89db0db228444c789fd1d1f0ed47694de387ca1bd41a682691e8a28342b6861d13ee12b41c186c710461d9c3ff883d081e160422d845d0b6e285431486450cf9311e1348823104a1d9c3ae8831111e15a422e8a150e92286c771872f13b618fc1a9898e981b1e5c1a68feb04d21bfc46d88d70c6214dc39187251cf61a9c3668c0d065e180c306820f042608540d88de30432087c7198c4704ca19ec06180a908a9303637f87970a6e0d3431889f708ea1c9435387231fd609a460686f5026613e4412875d111e3a3c1f58fde9d1f3fac13483251d1d3f7e13486ff0652183c31987391fbd3fae3cb834d1fd605047954feb8a361e5c37f8feb065e1a9c35d87250a2618c4801ca070a3e27b27f5c51b0c1a1454795c9f71e4714745034efb8dfe3caa3cbc6ff14321e5c7f58efa8f2f1e5c50c82691d9a36c40b28f229ff3190c3a247978dfe28643cb8efb1ff21d341ab898f20031bc4311834504aa1c347ffc36b1ffb21fc44087e09ff73fc43074efb8a36148477d8515140d3fe63cb8a1904d21bfc3a687530c86363c3a386af06560cc40b2860d0a2a3a3c2908a068f2f28641348feb0f2e3a3c0a78d8e9fbf1cbc50d48398de2222c44787670eba21f44128fde8ec71d8c41c4feb8a423fda3cbc7970e993f7e27d84f90bc21a3438347979fbe04cc50c82690e721d4c7f58ff70de209a427d85e107ca3b944f6887d08c61d9c22a8797013a06127f5c823104a1d9c3ae88310f3215a40c2845b1ff13f7e0998a190de209a41f18efb0282281c27d88230ece21f41f58f9f93da27dc31086c30e0d3bee290852d140e0fbc4f645a581be043a276c4dd095113a6274807109d909a62d282150426183429d86ff11b6235c1348a0702823b52134c2690a9a286a674c20104c509a66748541140d0996134806b04c933a62d2820f131e0854109860d0c0614ec37f88db11ae3b5419281430e8e3b4437286e313b6043c4fe8a1103b203fc0dd8ce88b4b16942a289fc8b4b14ec37f8541140e11f42d28601028214622d2c541140e151c50d86e50a761bfc3a3873f06ae0d542d2898e908f16c450845a593b611f437f88db11ae0fd477d8511028a050c28d88491fbe183c7f586110e2a284450c856f0c7a1b7c3788ee510fa1d9c4238f9f072e16927fcc09d08a93fde0a08a0689af208c3b3885f0cb9134626b86ad09a13fd637986db0e553fce322860e9fe30fdc1f980249fdf1bcc3838fed9f1e3fa27f5c3b50dd216d422c844f048e02fc0544fe98de61b5c31d872a9fcf15bc2d24fe584b219727efc1b503763f7c5084fe38a7615342a78a071df627f27f0c5770c963f7e1da86e90b693f763858fdb8d8627da7ecc7490e813f5e1ab87409fab0d643a04fd383ee07c42ca4fd18aee15ec0e94fcf9dee1ca242bc76710ae17c276ec5f10456216444087b8905720ac76e8f429f9b1d8c4154fa9836a3ea43af43ab8dfe0eaa7e5c52513ed3f2644088249f8f0fec7e2c3f9004907160e2818d11ae07c40d54fc387e20fb40124fc18e523cd679a88249f7f02341bd80e700493ef614680249f771864445876710be3ee612e865a9f233e444484f878d261ca2424c5790af600923b0c9f70c62286436187088ebf1bcc397422d90ca20020e2c25d038a1bfc4248a110aee1d844c7820f1f721bcc31b81cf13b61b6c39588910ebe1f24445876710be1f7c11681b50cb616dc7dd832904de1abc1658f870b5d3eee199836a9f73184430b860f07d627b27c3c3b501fe27f23b0c849142215dc31b81c5036a09643b086d50db227f41da85af0b6e3e1a7d2c65b0f7721fc44088608ec318dc37981b50e56224c3b087bb0bfd08b64248a110aee18dc0e281b5045a1b5436c86db13fa276c1da83530b5e263c2db82591f0d3e5e774885e9f0f18642ff865b0f6e223442f422d909228442bb86370de61bfc0e281b51f6a222c44987670ec221f43dd822d141a184c7c38fa513da17fc4c7820f0c1e18c450c86c11f2d3e963098fb511161d9c42f863704ba117432e4ef387ca1bcc7794f879f6a223c3ae882507c60fac1fa89ed140e1bcc2a685c593ee12b623a852309ed0eae1a68724845b3ed4447875d104a21245088577038a235c11683e30bf20fac1f983f5140e15341d585c5095a0e342cd4ef3911e1d74412888b0ece21f429387070d1a13da256c6cd1f0d0eae2fc85771f4a16541d5869f0b5d08b67da88930ec21eec448875f102e1f242bb8637036a08b41cb83b50bfe27f44c7854f039e276c07f82cb0d3612b2424c637036a15bc36b8fb511221d7c42485a31de616e47dbc57514193ed631b8fb38de61caa779cef30dae15bc31b86f3036a168c2d285b70b720e5c506872b045a223c1f185f907ea1d742ca8a07104a1b342a68f879f3a2862116c1c50c3218dc37981b51f0e1cac44588930ece)) (q (ReplayFast.packedGroup 6 0x10062008a150c5618a44f6852d143110062fb851b0bf2145c09985110a763e6c50d875d13c61bcc30886550c6e1d2c3168631141a27b42b6845d04121cbc4458893111e22344328881107a217c42d87d30cba17c418983170802086434785849f373ef450c86311f3641127ded02f140e15547de89e3205e281c19c86f70c2217dc2f9904f13b63b441ac898f0416414c3e88f9f911a3e7a829c6f70c2217e42fb8313061e04cc34785190a2a1c2423e851b10fe27f44fb88810a8a1374828c8330acd413e37b86110bf217dc13c904f08e211f44fe89f70dc21b0c38485df10fa146c44685150fa204cc188504f8dee17e42fb85110a32146c099904b0622413679c887ca05f3ef44f1902f208a2864825887d111a1f4441183391e8d3e9e37b8fa69e8f1bdc09b8eef062217bc7a3504b8dee184419f870ca09311ec29e84f6a08f1bdc09b854109f541167de89e30e9218c438a8717142a27b419b845d04ba39c470b9041819611bc81ac07304d940be290851f143218c44f65005911a1f447774fbd8bf617e47de88591432281c7e585fb0b8a1cec2fb88db0aae27f48028133065a0cc41468285021e276c07f8cfd02ca3362802c5fb10b2281c2e2855713fa11ec2fc8fbd14321bc41348611200a13e2806c2651c493ef642c8a070dea1d7450d85c504d21bfc1a68fbd0c6218a44f68a1507ca117428f8de30e760cb4099900989f61d9e41187671fbb20c42b44fbd869a1d7450d85c50dfe3f7439d87371f793fbe35c860e9fbb0d3437f87230a3614dc6f189ec9f7b183c35c83289f3321243074c0d910220ca423c6ff06ae194442348598b8a1d742aa8a1a908f183c28683fb07f23ef4198475d908e20943ae888f10461d9c43e81c5143221644c7820f0de609a437f8ee31e22276c199828506a60ca2423c1c514321bcc1348c0d13da211c81785e71e063e6450384f70d261cb27ccc847038a28642e282690aa240544fe4847981a27b44238611038a2864379888b0ece21f47728f038a5e27da623c6d70c761ca2606c8470c22071450c86f30c5628541a286370ec23e3c6064847838a286462388471f323c0c2ba8577141a2844360861b1fdd3c0e3798c470666211c7cc8fdd140e09a437f8859131e083c80484f70d261a340e28a191e061c2a7dec28b1f793f760e28a1910b2263c10786f30dfe40d4817888b0ece21f47ee4f998dfe146c7cc8a07201a40e630286b70a2d40367cc8a07038a286442c898f041e1bfc81a902f11161d9c80686150c4228544f686471ecd40d6319901987ea183a806c333038a28643798f9f90fa40627cec25306d50b2e07f82ca9f3307148064edf90723e1a623cc47108f071450c8859131e083c13486ff11b6235c09c8141027a281c4248846988f071450c8859131e083c13486ff11b6235c19786b9188e40cc4238a06988f09a43798859131e083c37f832d06a6276c771832f0d72146c445876710fa071450c86f3188e281c2998f9e988f071450c8859131e083c13486ff108f40247ce41c590b2263c10786f304d21bfc1a681c5108e0cb419786a70e4a1c7c28d85370a6a27b44fb8a0707ca311c2564847869a21644c7820f0de609a437f884706520d4c4ed86db1dbe1bfc42c898f041e07140a08a0711ae236c09c813d1092402409986f304d23e6427f500987c63b86329860e908f050450381c5069a1bcc13486ff0d4e0a1439289db0a363b8481c41c5869a21644c7820f0b8a09a437f85f30bea17e430886310c5218b44f68a15141a18dc0e29035140e0f9442390090652094412586af050a094c4ed8f430896222c2da87671422217c81fc5b90cb5402609981c50c6e21644c786f304d20d4c4ed8f43111e3eec3ae85b70b7220948044847838a18dc42c898f041e09a437f832d065e0d4c35789db04ba211c7a15035869a1bfc0a085351db53fde0ff830890b31bcc134863f2082216419986f310fe0d3450c862320313f7e44687de90b321647fb885902661bcc134903f1fbe18fc37982692069410e2318452a0831d7481ac88f0e5d216681a8a0710b240fe28e89f6a07b0d1481dc25506d540de1f584289f530f6c03a48598c7e1bcc134872f11161d9c43e885914321bcc7734859a06e09a431f86f30e5e223c3ae8859104a40d450386ff1df640ec392872313ee1a7c3538475065e13dc10286030c1a08541f289ed0de618fc50382690e5e223c3ae88592076222c3b387df044e1c9c2e288db0ab21d44231842f06c602647d4825501520db422982f109920baa81dc6110c6218b44f68a0d07ca081c2b685f0a06f09a431f86f30e5e223c3ae8825206a281c81b8a1920733e6427b83e50a6e27b281bc2690c7e1bcc81b50358c7e1bcc13488db11ae40cc28d9035143240de397888b0ece21f4773503591ae236c29a90338dfe3b5c1978edb05160a347e350318c521d427c1cf8300ad3b5e37f860d0426085476b502f8de630323e7c82f0f9d40b623d84a8a0571bfc1ab8744a05316ac2eb50278ece1eba812c62b0cf9408e3578328a04318dc394501f90b617c280ec6430e7d3fce1fa8ff2a03703fc68b50199fb61c2280bc6e50e7d405637886d90e593f1637f86bb05160a347e28518a0271bfc28986bb066140463ae887e908f222c3b3885f0cb616dc2dc8846a01f083c30750059046) (q (ReplayFast.packedGroup 6 0x41d283cc607042a084c35e907788fe120401250758c0e18140478848a0e705e40b9807f013541c630f81a104411cc631e86d70e613a9663f82291bf537f66fe8ea4939718fc31d89caa0df1914836c3eb08a941ae6a98ca3052e35da834c05d002a06ba66dc043008a0bba62fcc5f19b605ec6904d259a4a337c0bd8c62a0cf19142318682a0bf191423486828fb71f6c3f5905ea04f3ba441e45a38ade18f436f85a2981b082c813487f981a21fa2d1c1bb0b45409e31f84778de211da3e8d0270fa14196360861b0ada1bc441e87bf10fa161415084930e1d3f7e360861b0e131bc438447b590ca1ed26dacdd7198a0a5c72247b79fbe1eda426ceeb06d11f3613882f30ada18f436f81bb1b6a0b1c2db87cd0b461fac426470b8de21c2a784c20b1e11418e320867e9f170d546f744778e123e2c23b4fed8a921ca274ac6f11fda1c22258c4b10d7937f66fe859f1d291ece0d087b2a0bf225c7f447618ec2417a830c209066e3e9a3d9c6c90ada187c12a82070682160c110884110ee1eca82fc27105e60b1a82ec6030d05416e1e48aa69e7f3cfc34e4aa7954e015a82cc06100ca098a82bc4630cf937be32187409b6b00cc01a8db51be215fc6f750558c8216c2829cf390fbd208e411888d1062158a827c28505cd210e4328842a0971bec37f823d06c1168631d85a08edb21d43b680569f7b3ef402b5045908221dc441502f824601d2811c23903a51e3e43c878e9faf04b47eb486b910221ac34e476f8ede015a3c3c87b0f0d2a9e3bb876a95132a2428e851f14f92a265448529154d1f2643b87c8a0131b24436c87710da1a723bfc8790efd401637d86fd0ab11dde43d87769fc704bc7ebc0c700e93f3e06480748edf1dbc077885d0f153ef63b68875100d3e7e05f80749f373bac1b34f37826201d2781c209067e0c4a77ac647049d3bce08a811d09513b9677886c30bc21c1a738c3130b8a13fa732c2ef05ce037c09181089bc71bf432783f50e8e1ab42884859829a05646c6484b851a0a2c7e148178df619447eb472f8dea09e409b8f1d09f217163ed87eb105911e637d86e30c921d02200c6f71dc50b2e79b882284d31b841654093812610044f18479140e09a450c863113da147c6f1426988f2281c37a840113c61d7450d85c504d21844397851b1dca21f44468823102e27b41f2884a902f10044f1875d143617cc2fb85fb0126205c3ff8357131e18ac132834504aa386a40bc72f0802278c3ae8a1b0b8a024c2ab89fd02ca27dc27484dd1b511cbe23c8a070dea205c1998e650c561cbc4f6887d1e060f94446882310b1399623c8a071f962854049825d1c6a36b446ac5d31117031c0c4485988f2281c37a840113c61d7450d85c504d2212e27b847b0aae27f240bc3450802278c3ae8a1b0be617dc2fd80930ffe0d5c4c78817142a09641328e1a902f024c31589ed1e060d1473e47ffa0461d022f8c877102d11e6200885913c510063088479143218a43188a1513da1ffc50385f10bce212c29d855514361174200888d10be3e5242dc4dd1d8d17c63ff8a0708f22864104862d141a15b43148a150dee1844425853b0aaa286c31b85f11dea1d7a425c479143218c44f6862d141a27dc1c187ff140e11e450c863113da18b404985f90bee235c29a851109060e4c4fb85291d451ffe37b8479143218a450a863113da0f943ff853b0a3e117409b90088fff11e450c863113da0f94104862d141a15b43148a150dee024c30885f70be61ffc4fe9017143618dc2f8885b10ca224c400c54d0ebd1ffe23c8a190c6227b41f282090c5a28342b68629142a1bdc04986110bee17cc4008a1b0e7e1ffc37187d71422219431a901e900318dc2a486d91f9d1ffe10486f7012617dc2f9873f0dce276c13c8337061d1f4e06580748f971fac3ed47618f961d6e432884a88f31bdc308833f1f3e11e2397c6110c56189c4f68a0d0d823c0c387447984120cfc37b85f70fa2222c23c8a070e5e286c189830f02661a547f1872c8e5f082404985f70be63e9c4ed86e70aaa1cfa23cc7d104120cfc77740939f36286c3ae89e30126281c23c8a150c5618a44f68a19067e0824293904b200a21f223ccf9b143611e4049854d140d11e67cd8a1b0c6e1bcc3978f9b14361d744f186f30c22222c446887d08f227b43188761067e286223cc89310ca216c7cd8a1b0c6e024c503875d13c61bcc30883e51de628643168a0d0ada08242f8440191161d7a049cf9b14361d744f180930c52285431686310e2e1c54200833708f11cae2b6883d0ffe161410f841488f328344f689f70706235c732839507ae117473840938126286223bc88b0fa206763798fbd0e55024e7cd8a1b0eba278c104833f0802412c4418877101e221443288011086184446c88d513ee1b0c3e985e70bca18dc31d8a150c56189c4f68a0d0706103c2c08585082602d41e581e9033a024c2e08853105e1dc43ad805709ca125c23b8479000d1f4e43e888d0fa23e6c50d875d13c61bcc3e98fbd8d2a0c3a3e9c88b1f363ecc50d44019f36286c3ae89e30de61844200847d13fa27dc36c87d3143214bc4f6862b142a0cfc31b876110fa2234445854f0e511f4e7cd8a1b0eba278c37986110c5a18a43188a0d142a27b42b6863704120cdc12e872b1116224c44688650f5e216c11284050be1) (ReplayFast.packedGroup 6 0xcdc412512d825e13cc895c06d031144a62f784fea24f04b41834eaf89463aba892c06908dd448e13f82baa243445443e8f3910c9447e0908106a23b1e1c3b4511b8d86424c7c684aca2330d2c3925117828240ca88ac6c321d5444e0a09106a2230cdc1048312a21f11cc24b510d8db21374885c72d1e36159a884c31b06bd441e1f785330a2d441613f86bca2071b0c26e90d30e154406197820f06c53ef67de8460a1ff223c8088706a1fb186c3608706a1f714dc3925023a046427277dc34d1df543e681184aca1ef43a425650df88ea437a87ac3b5089d43ce1bb838ca1e31b8c324873ea1df16dc2d750ed911e4044875c623068a1c2277fceff09ee17842f387071f1e1ca2874cfcd112a1cb2873c26f0d9621b286fc6c30a4a3b6c77f84f7111e437a872cf0f0e59438e774872ca1c33ba427b90df8bce1ca286ecfcd09f1436e0a0832ea1b33e3c38450d7832206aa86ad04d0621434e44390d18ec6159a867c61d09ba1b1c23985290706125c207822d1021433640d8868a197192437183d307c216ba864c1f703a1431e3619092a18b0e143ee8056a18718b4366871ca183022422950bf9b52366c2518ce4a17b1bcc1398729217721ac44750a18c5a42827ebc3831fad42e604280a8a16f04c427950b58a421374828cedb20a142ce1a4832ea16307fc17f50af8be2209a856c20f065142ae85384faa15309cc1884f098c3a3c227ebc5231fae12b2853cf8d0e1d429629984289db73f248088eda9db30e0c26e84730d8e3b62851c1010f1e1d62850c6cd0b25427e0a68da6a13b147c1f28862a137194480b50998a3e421284bc6510e89425624b88131089424e29686210e0d42463108527210e3e34383508f8c9e405a846c8331f9213e2845c5370c621c8a796c52b1e59422631885370e39421e23d8527210b0f9427b50838dca155c7765049872210b2811cfeb1062159a80fc1f903653f6610085d49faf125c40788269fab037c0834f8b89a2133c24081069e3b1b1c784c3830b013c1610583169e0707e40d54eed8c9e1cfa756c09f1dc9114630084509c0338042cf8eac9dcf0dcc1db4ee58eaa1d62256c3e50959211e10788469ce31bdc738472b8c3e1caa2efc6f10bbd3b8e1049082811301040444e6599b6399276dc6f11dc93b5637e8ed4911b1bc478248818de63bb23ffc6fb0ffd111e023844690f71bfc76d48798dee3c72398c6f30e6121de37d8f8a90eb1bec7ea48738dee3c222d0c56f0b4121c6022902290df07fc7eb48658dee3c0a431c6f5209121763788ee68583048c16045ff8c7217fa41fc6fb1fb120ee3798ee2895b1bd425643138dee0c4a2c0c56d0b0103b601480ec834700ac0d14387805a0e1a1c2c02d07090e260168388812b009c04a410180760402078c02901e1028e01c80a2837f00f40df41c1807a07020dec03d037903ce01480f2838700f40e140ef805203ba1cfc03f073d0e8601f83a0873b00fc1ce43a5807e0e921d1c03f07451cb6379872c8f6322043d8480d910220323f8c881107d1dc64468770800f217400347a390ba1e8a3bdc85d0ef51fae43a87f08f5321d43d4478990ea1e223e2c7eb0f891e763f5879c903720ec40d48139076204a401c83b10051e6e41d879a90ab219480f484190ca218a3e0c8770f81203e43b880e8feb21dc42047dd8fba1fd2429c7dd10a920263ee88088ffb1f743fe482f905e214a3d5c82f0f551d5e43d87568fdf21ec3f7475590f21d523d2c8790f491a76439869c90d321c434e477390de1a723b8c8690d39015e3b980568ed71dc402b47698ed6015a3acc76900ad001e3ac80068eaf1d5c00348258a9a04dc188869b0de60c4c2f786950bd21ca44478881104a13fa187c6f7061d0c5e37b831686231bdc18843158dee0c52383c6f10e0d1c3e378870e8e1b1bc438644fb8dea13ea27fc6f509fd13de37a84f689f31bd427c44fd8dea13f22c1c56d0b0516162b685849e03010c7804def8df637ba82ac57720a941be231906ea0cf18ac8334ff98df63fe280ec6fb2039378e2aa8de2a057194481550178df6405a7bbc0431eed3f4e2ba8fd29f0b00c47c245a5808616927bcc6ff1ef13dce0f88f7283a301140e841d3808a074a0eac04503a9076602281d8876f011c1db47438df61d0a3a0c6fb0e811d1637d87448e7f1bec39f47478df61d1a768c6fb1da1075e02281d6835b00cc0d645158dfa1452289c6fd0a250cc637f83308a331bf428c45118dfa144228bc6fd0a2d3c7e2988f1e8e431be439041998af606621bec57906f916d62bb85b48213010c084410b8086042a087c043021d0436021810c81530104054409b805e026a07cc03101f1041e02181068b2b15d42ca45998aea16622d9c5770b6516c62bb85b08b5f15dc2d741ab806606aa0d9c033036506be01981ae836300cc0d8438f806a0e3a1c6c03507190e4e01a8392872300d41c84395806a0e52194c6ff06510cae37f832a865b1bfc196432f8dfe0cba789c6f11e25165e2ba85968b3715d42cd47258df21c92391c6f90e451c7e37c871e8e3b1be438e5069806641a281cc6fd20713f460228fd0a1070cfc09b8f491ddd30b610e821918591d563aa80069ebf3d7c6b540898152021c044860ea103015c07687870ed541fe4e98259160141f61db857906f21af283dc6bd01d2)))) (q (q (ReplayFast.packedGroup 6 0x46ac77386ef0b360a8c56651ab9eca0c841af4f1b8df20b5478d4f7b8df20c1c7bd8f1b859a3d945664b338b3a118c31583eb13ea191433b81ff166601b403480bd01860c1c7bd8455085a0b3439d8ee706e61d3458286f91e360e42599c59d0c56118c3228b3307d61bec39d873508aa43fe11e90ff1dce10b48d4c07d0151454603883069dcf0f3c77350ff83fe011c1f589f5075201d409184d30d4a1aec35b90fe966707fc1f5862b0c8a1d3437c8b3306020c1c3678129226215ec2ba86b906be0d2c0d682bea263183c59ec23504c52cce3a681ff008e118c31583eb13ea2ccc17e80750a6e3dc2599c2cd05aa1d342ce81ff08c618ac1f58645061201c456683af160a14dc5654b1d96662c7459d8b3d007a02c40168fbca1ff3d9455a84549e37011c2ba85951eca183c35e818f08aa021c83b4acb875e1be41f58429156a11545658f64960b1c44366839108512b3637c804720fa3b9c3888428959715d41c84ab5847a02f41314ab3866e29724fac035005e10b24f5c2d1047244c241cd1510a6614d4281851b10722ad45658ab30a3627d44f5887d1dd220ec8d4902d147d2b2e28d827f06920cbc1078acd15672acc8868aca959b146c311914321fe46a255ac55122a12a5e3af8a059e3615a241cd1510a6a281441c851b160a2ad454b87630ace13742a88acc9fdf1bfc10786531fde0cba794c6ff050a3ca28d4d185235144e61429138a35340544db449988e612628d3c1210219468e32581cd0b6945ae07687870f212816502853522a131760bd8c5ca2a320e456d4a058aaa281256ec27122a12af614282e8940b20e428d8add0aae45ac39d91a3157a146c51f80ff234e45bc502885d1ffa3cca8d3c14f0b4a33628b5c51b200226f41ab916aa34740b480089bc9497292c38c89ae952f221c28d919d15be14cc55a90c7152d45661ab820f102e1abc1984a4b850a0d548ad917a938f0cac19686af0c061d024d7c28506aa0caa41cc51b107226bc29b91a3138e292c8ac51a3935e468c09b8a68a34b13742b351a3905a1f2c4d7911114d145d630e9174a33f1dec3c5518984e60cd4188513f80d209aa89cc35321df083c1984a9f87ca104a4d7ca9f107213d42ac8537135e2a542568ab0938f13ec27c83e508ea29e24d7c7511f9a22544148843069a14dc7a28b0310761d7c623872d147e1774319863f0daa40b44d790ef138d20867c18820859303fc37082c88fff0d5c3ff4a9f9072146c89c85370aae2a7c27b83e51529208641084e6a273146c7f588310aae159c89acac91e3b137455849c3a0f20ca24d7c9c3135e3c744d0502d850a0d4c8b24edf8db21cb257bc137226929ae310870c939f037c08448399602273c27a851b14d63b7c2ac8839231228fa41cc51b15ee29b436d88389dbf29ac4e7851b227e04dc52890b5227129ae4e78a6b205a3b7c099919ea3431a4c2f384f6a33f0a143a7919f1b260594195519f8a360d4c8b4d00113993b7e28d84f908ea3b7c55a502d94d60a141aa902d02660cc4301875322f540b64e7851b227d29ae51f902d1076223c808851b10b9273e27a851b1f9a273c3a98a6a85930bcc13882c8a2cb083c8b490ac95ef04dc8b249cf912a1c9c2ac919d188e20ec3af8af7147e18fc4e7519d912a221c3af872d0bba1a24383519b826e223289ac339226945ee37383550e81456e301833094d72c0c7e688870a36456c2ab919b026e29ac8bd8a50a337155c7e68887105a1f2c28d919b15662944446c3391119466e41687cb23364444535519b9f9a221c8bdc6c30e1642d419c8a58a2cb0ce48b2515b904e17c48ad917b147e40b4559913d1595456e372915b205a2c028adc28506aa456a8ccc2850d7946364168fcd0f9622548c64a4b88ea12b452584f8a32f192c37483b50b5d46560d086c90b05464e2f78316a313464c76f813714a23b6c4479188a32729b455a9191826e45e28c7c88f1e1a21e28c6c75f23171cb42f48695062d46265368c4715ea0ed476991851335461e19e8872a30b18fc3af49cf876a3b4c4e751838d861c2a8c0c6cf0e3d21d6373865110e945fe1058878862b04dc18a4a4b826e292a8bec1a1053944fe89f84f8a2f70d5414286e722b7456c3a0517988ea13e28bbc65106ae1d1a8bac3830b0945ce1a4827f220245ba816d02d160545c61a48f78a2df0d248a6516d84fe41e47bc502da05a28fa799c3431e6527ae849870b068627aa816c51b0aae40b28b5c20f102e1ffc357916982b20cc28b3c7071f1e1cb2877c3b521dd459613c91349073437c8ac8838a2c741e419750f58c9643d28b0c62f22bf1b442c9515d8bd613da8a9c6c50c46454a8adc603066205641944f438c7645444488f4293eb1b1436189f4a2b304dc52851578c42429a8aac11f020d454e1a3870ea2a315bc36f886ca29f054c197514d84fe0caa41cc8390e59452e2f784faa29308541965147826e0c5c2f79046a28b082419f8fa6a05b2b2455880ff0dc2137481651438d862ac2134c27904d14336039806f09e540b676d8815205912a686684a8a28303fc37084ed88e613b289fc557153f11ec23a8a9ea27b03fc37084dd205944ee07f86e1205944e62ab8a58a26f09e418851359e920c42899c12502191f163e2869ca26307d40eb47ff8ca2083c3ff4f99828a050c1928f98a25f) (ReplayFast.packedGroup 6 0xdbc1b883b71c59472e79c87df06d14726063826b00de0622565c6151595471e30a86c506861c228e2c2c301fe469c68851c38dd619340e785b0a38321043f251bb8d9e1c928dcc41b084a183a176c1e7005600ec08a8f8285cb0bb435782e4a35f046c06784a3020144c61f5842e8b0f161c1c750ff8f4a06fa2d0c0b90b41039607286bca097033c07750498b1606ba7d4c4bd02113e9616e86bc9ef70ee42794f71a33e03ba7abc58d07213c6e20e838c974303440774b9f8f0e03ba5c9c2c5031607025c7c3b508c61762051c077014506767748f3903392e0e3f087df1e1a3ba40ce4b298d721aac17546998dee1a4442a87d711260672348c6910d322c767d98b059e1e0c3a565cfa50e0d27d60fd81ac853b09c4179829c93cb031c7a747b7806a3ea2377c58d07291aa61a286ff0df2169e1a0833713c9168603e809a87530ea437c86fb0e990ea623186450c560fac2d384550752183c04382450b422b2c21745a18c8a118c1f585a708aa18ac1d4860f048a113c354868104060f5458285d70dde27d404391b70b4246bc3db8acd88fa134a4fac2d50e6a0d722d0c51b0c8a118c31583eb0b4e113c22a86a90d02080c1ea83a90c1e2c142eb86ef048a16841b0874915b2299c8d88afa8ddf091402383eb13ea2b3419083010dde1b4439a907920f92c16322846307d6169c22a862b0752183c1228087089e1aa434083d50762170c8248acb817202a24f5c4dd155921be36386c913ed1ea634a830e8d53191423183eb0b4e115431583a92095169e1d4862b08c619142d386812096118c32283eb08a6118c322862b0b4e1a040ff873b07520fac35487a9060e01a47ab91308f530b5416890548d5307fc39d83eb0e9a1be430782350f523c6c35447a980da098a354c3eb0e761d3437c81ff0d5246e47bd806922611aa61f5844708520ebc1c845a787d618ac231864504061aa422983d52382118c1f586450d52114c1ea867707520ed41d885a70b560fac322873b0c561ea41b086ff0c1e0c64192874d1e3e15623d4c46307d6191422980470e7618ac4fa824d0422083c106860b004a0d7c14487a90d7a12142ac47a988c618ac1f58b050e99070e0ef81c28d531cec1d483eb0c56191422587a910de16d435486eb0c1e09141b1486f85a2091c1b147a98e760ea4231862b07d619148dd43a987d618ac23186450aee15d435b86ab0752080c2eb83d5238e113a1d4c5a108c618ac32286550d0215d42bc83eb238647242bb89eb238643fc3d4857b0aea07fc0d680c30aee0fac87f84550e76011c4f589f507fa1d341d4886f00ea04445658b83173e2e94590802b03d20f2401c8b8e95971a8c0ff857707d643fc22a873b0e9a1ae41d480c3008e1aac358907d1596109c4fa8075022215ec2ba81ad07fa00f458e8b2917da2ff45c980b1005a0f140ee8fbc963b00f41f589f503fe011c06184550e761d341d48075079a078c58e43a987d60ea48e28f70963b07fc1f584550e7615dc3a6804713d61aac35c86b10d460ff40388111025204b483e8acb084e2c740148b73171f3ef40588b1e964f04a415f47a983fe15d42bd83fd17f22e84603803d03c60f2c59380b108c2201c3d481ad171e00ac0c5876d038204441618306a39310b41e78390a1ff1aac358857707d6112c05e90fea38707fc1f58ab508a51686231862b07d619142ce85a108a6113c8e185750d6e1aac8e3868103fe2ad28e3c73b0406175c8db83db09aa10a43a691c58a6215628e1c46307d619142d08453089e1cec2ce862b20961a048ddd1bb0df21d328dfc48f01dd46ee101873b008227d43078087048a02a41b1836100da01a405c82d5059a0c6419285d7061210bc36891630d7a14042ac504b817a08f48258088a35b0b4c08645a1a35a18ac23183eb0b3a168424e8ee7085a10a40238645238646fc22a807d0a6e1d3437d87350c1e02a435186b9047a46ec83e51bf8c56118c1f5859d0b42127477391bf0851470e1f5862b08c61914036806b0172030c22a868123833c6c2eb51ad8c56118c1f5859d0b42127477384290c8a46b422a91bf8e7614dc3a651bd80d601a418451bb87aa1a028dcc7110e9946b6315846307d616742d0849d1dce10b4303860b0c8a02e48d64b3388f611cc55447b79dce011c10183d50bae1b448dc45a1808e16741f5862b08c61914599868104060f542eb85751e3611542d086fb0e921cd43078087048a46bc36887b71dce46e683e82a30b351ede8db80470f6e134a8dbc2d302460c1a3dbc087048a081437d83eb13ea0bc435286bb08fa41e43db51b58c461b0c38447b7813a02a405c842f0a361edc8d9c345066e29ba3dbc7b713a626fc4ce91b18a823b8a3dbc63d04aa08bc3db8366a35f0c2403480a88b43118c322862b166616843404f9194361b2c55c45a18b3a080c1ea85d70dde0b4c16a83970b6e16841f58f1b08aa15d48d7860f048a3e428d7c6b309a62b427c8c361159b021c30582cd05aa011c4fa80a900d202e4184842d0da241e477345a18dae3fa47c885a08ddf0fac78d84550aea011c4fa8301060e1b4403481230dde2b3435786bb09a52b3656686a90c1e46b61228088a35703a40124acd89a61acc307824520f20d72377c3010da23b9c377859b05462b343a64f1b8aea0fac39d874d0df21b343078f1b0602)) (q (ReplayFast.packedGroup 6 0xac435e40838c9616c2040c0810106183a951c4b925454a9e1ee8125097213aa7abc3db1ead48f60f8923ca54b01ac039809b003a0e323b7c0290edd4a8e09289cea54310e4222860ea53f0f74237529d8c9e1d1a94dc33510e54a662ab9176833b08240ce52978db60bcc7cd8fb2a52b0ddc1c94a89a52a2a24295852d14e94a562908a88a52708dc120860ea523031420d808301354a3e068829701d93dfe2c58f7ea51b049425c8108a51701b403583912513008c0d752878986038c084528581be3c02941c20303f616527a0c0cb1e813c6e1eb8f1a977302144244b3196622e1c5dc829b16694a0632b8b72a4ff2cbc08d8b74a4fb017c02d84f2a4f707ec8db5279852a046407652778eca0db293ac13124e70f7427952718b722a4a937c0e9109149a69348bed07862ff2936c6770ba149ae3c580ee817302e48d4525d825613ca59cd25d14212cc69358b3905262cc2935c295052e2e2a593c301164e0c1a934c3cb078e2f92079c7690f0e03ca933c427072549961568c04964300f401c8b20a4970f4c9254b7996ea2de42af8b72a4c701c40398308a4c315d42bb8ab124bf2ab42dc8aaea4bb16e450a525b8aea15dc10185d700e20c22602c5750af630123dfcf390f7d49662bf8b6e89a71aac35b84d50876134a92bc73b0ea1491e5bb924716e949562ba857b03fa06ba929cbef0922302a928cb6f09222dd2927c5750af20e42926c82f0ed5492e2bb8579096a0eda3b0c2f106cd168e36f85a303761d82924c3d7071d491e2b08b72a05300c4814524587ae0e42921c5750aee017c02e85d4a3a303148e84c0583f606ba5facb6716c20a5c5974b5397ea30142518b52a48307cc0e9502981b201fc4244c8d905a1f2c1884c818e924072596c6cd0e492cae09f813b0049257e8308933a0a60daa266c3d520510ad601d8c53007e320c2668b2d0da22cac643893307aa0f3c64682b5190124ce368803d18de00fc64191db190240a464682b592be24cc6368491056a313a596c03f19062cb45958c86965b3e14627803f190624cc2488c81079e3e14627803f19060dcc596502983ee40a24afc57f12bd476e1b98390965b133401e8c6f23b631e449988d909220a5c6408c6d0b220e42595c125097a0f4c27745ad87ea1152266cc69024200f4637803f19062cb459584cd248216b47d48106a48300f4637803f19062cb4595911f0042007c07081d5098a01cc1db44cd98d2048401e8c6f007e320c5968b2b05be0b8c16e82d71f020424262c4c5099a1af291fc1f503a93e967bb8fa5020d3e1608f8f84a47b06340d5523b8516084c19450c98b6a43242d752398b3607f42c94c37986e375410d8e18a46f030c065842ca06705042999032a46b02ec85c46678ce6199c3074fc58d763f12919c60d0426085476a523186aa3b42917c3eb08c643d2916c3ef0a214606314915786964602343c6d908f61a1a843d0870a4e455a77fc1a105391a1e2908efe8d0b1a1c2f98684a457048408452298d7614042858ed706611eee87587bb1f711dc613886e10ee1489e3739198a44b154c3a3522388b6113a910c12302193f1628c83fb1f893c862a986e50c9e3c841918746a43f11f4267521d876a1ba42674fed8db23fb290dc50b20653dbe2bb8f6ea4330dfc2c051998dfe466290bc7cb112e3eca90ac7490e3d484e2dc86351f7148460fc8262a41f15042b3520d9f6617a4187520b84ba0882904c28506513ee630c8fb8a40f103c22d867ca40b170c320867ca407190c80b47c5880a089214ec29d04e21f12900c843105147fe0fe81b2a3fb0f6c1ca51fb8c6e1a628fccfcd110e1c328fbc6fb0dce47d613e86bca3e7082418751f18dd61af28f7c18d03a11fc63f88860a3db04bc8f5c0c9031147a67748fb2a3cf0a0c07a82baa3cb16e42c051e38d8a0cf438451e1828211f4883516d8dfe45b28efc52b0d861c1a7d4c0e301c21af20dec1bd0eb110ce0928fa8885710cc2fc842aa3bb0a2c109832ea3b7048c0fa82d7060947662cf81bf07461ff43d64f6d87220e343178f6c837b1e940de82270151475e2fd860d085d19861ef846f0cd61984307458787b618ac2c350ff8c4e175a22bc6d10b3511462288456a11f19243a34d0b9a16423c6d8479fa1fe1e7a8a8c3850fba1df2847c25d211d3b2e03991509c03380476551d1884611ba8e6c07300de13aa89fd1b908dd423e685908f0caa47348e88c6902fe06046948ce50b4a037c43a810900de44fa8e8c65504ca194411e8744a39b342c6b54ec3a3aa03ba69fc12f0311342e8e690f123b2476c8eb91d110ea05940a78ec303120484685855f1a8205f46884d0b9a7e05f46854ec38caa01b403580c70bb2449c76151d1a3b647648e6908f23ba031c8e882590a8a26e28eed1db23b2473487891cf23ae19540c48f4f02ca01bc2ec826b1d873b0c8e886571ce60d9472951dba11e13a2895c12f2256474a8ecc65504ba235471b51d7a3ae157c2ae8ec6a0db193c83651d79d7a156c75f4ec39d86157c76551d19c6e38c42af8e2ea39b423c878865501920624038806f08de097413691cca39f01c40c451cda3a60ff471b8e310ab638d420e8e29239a473c1e2838523a247563ee878ca3a704bc27851d18ab638d40af814f196634c408d8ba0a39f13a4718855b092238d40af8cb2a39b) (q (ReplayFast.packedGroup 6 0x4d4623a81370a460f949a88eeea7b70fd428a53d9836a16c21ffc3ff0cb94f5e22b859507b60e329eac7cb22214f4e01081469ecf18ac7b353d180de01a413153cf86e6114a9e6c0c301354f2e7d593b6a79307fc1314c6199ba06046304cd798b6335c0c08d849c9b037c97f4cdfa1724f1a65dccbd091e124c7264c6398c6337c0c08daa996f32dc2468cbaa78f35dc66a818118b14f1668e8d7702fa33529e1cc8f1946060462653c180d601a418353bf94320bcc52153bd86ae4eee107832c9f8b48cc7e2832ea7731ab428c50ef86ae43ba163c56f0dbe06ec16353b788ea0f9427e53b5a5fe041c07b82ba86eb0dd41c953b383fe0c1a9d8c37f08514c36986832ea75f18e432d53ad834e0092984c35326114eae91c939507194ea61ba838ca203440419553a794360bcc52253a5825603e2981c34126054e8e0fa81d295ff16e457f53a18ca6092a860c6030c0e18348604e4f84ba09544e84cbd9caa32f42488e4ea73f11d427e539d819609b21bdc37b090d404e809860d0a2916a691e85a90b294e6e78084d8a73317642ca539789de049409882e4a72b48e403983db035616529c9d2090c063b429c8c61904493f0e215842f006a3f0a9c7c6e725394e3600e8486a7170c1c15e538984a202f41365387a4663f1419852398b3648e40d553858db22a829c1c54f20294e0642b885e9bb3376410f8c3aa6ff16dc32d537d841e3de29bdc6db1dd23ce47d985e91f4d18261f7862b0c114de610681c903314dde36d8a2a8b07186c3608582a6eb0fbc28a4fc78d760a0c7e38518a62718e49894513a6e62cac2898515090a0fec012537389060fe42885371806601940188063060e0ada9b7cb2705714db6012804726a94dae011837926a920fe314883f0d3e1c7a9b4c2030bb54d9619a861326ca1f448b152978c6e0d0412e9296a6cf0d0412a820720e14d960d0820924154d8e19c870910fa3ce436d8fa70bd24362738c54d026e1d7c39685e90bce1a4c738503f84b240fa9b0c7091f1e20ea9afc285065d47ce31f82590fd21d7a855c3e50a4e42aa86cd0d91f65461e8f1904d230d458e139833b23e544fe062913e9f331bfc8b149c38dfe270a304c6ff1f310236304808c89cf046c27342a582520a92828c51d20a12e3e1ea8b8ea20714ac881510d8a8644327a1c6f31e8541e637f9078a0fb011c83e4efd8dee3bf290bc6db242d443e361910ea6271854989419d866e067240fcfd1103d486e280921a8d231794348535d8e0246ca85ac53d21693f5e3638fd6a6ab19249aa4ff58c6e3fd29a0c11726813f3e0218fcea51f046494748398a7620e29adc54710753b6e2928edaa687030c9a152df83fa4b7a8dfc1fd237d4c761a7931ca61f0d2c987504983fa4122959c12f25650b5608f82d4a5331b9494c52058c4e48128d1c6eb2345028e05680a2a6b307e40d651ad824646b2438c1f310e120fe321883e9f431bdc7d048778dce21da8f7c1f123dd0ad601c82b4a3b70f3c8ed535787b2493a847c6e3211d3dce0198f72a42f485c7d353558dc64322046c0e5011a051a9a9c35524114ca61419328a6a31f647e684fca69f1d247a2534d8f962224385534b87de14cc28a5349a59e16ba9a3c5dd0bc62c729a2c6eb0b693cde0ff8f36a68707e413642c790d61f1c1634f7d85a23df296fc3db25bd4d0625180d302014cfe01d81170ed9457e0d5915f03594cf6039806d04c6191c136533b8bf2115299cc65308a51bbe1ed86eea37f16340d747eb81a2046c8df4385823a1db2001c02d0fd61db40018384a66f02f485c53358c06183422c53338eee4bca998c2450c1d4bee06292fa9e8308047a0532f811a022c307532d8196080433c8266a6571084967532985020092993c02303594c961b98f1aa64719141f5862b0c1d4c860a18024a63f18841f28527081d3f3e0908fce9bdf1b946f751058dfe441298ec53723754c6e09e813910914c6631583eb20de4c5e9499315817a0222887c52f221d4c4e12c865a845f18e411744ab894e05f425553118e421c8c3678092965b18b4596530f9ef21b3c986c5fb0e494c2e44b875ea60f04849838109090a1442984c2852159479630991e4a60f048494389cf0a2d4c1623e85530a214c0e0d08dbaa097044c82553018992042297fc12305a6041a97ec6270b294bee210809aa3b302a411391d8a5f3020c1db40e581ce039297bc40b25e701dc97952f580de01ac0c452f3815a0252978c7fd00ad4bbe1eb842107194bb61fe809489d70f4c09784b509d54bae3bc809507fa0e32553c079016a2a9c96552e9893a13a2973c66b0bb54b9609784f2a5c70f8427952e18fee0e728f8c6eb0bad207e00f81d103a60a248f844e789ce2e7c40f52df8b1a175a96ec13106094b6e0988306a5b30dc41ce52d787b60e4296ac13125a70f8427752d18fee0e8424e810ca59f0dcc1e7838ca59b0f6427552cb816a102404a52c9816a102c963c07901294b16372855725394b0e1de839ca583080c03a52bf825e02ec0c452bd9f52042295dc2db05c21af216ac0d702110b3616a82cd0d794ae60fe8f60a56f1b9c3a152b58c9e1d12959c3dd09e14ac6005801300e90abe004801100e90a8e15782a30d794abe2068094a55b01a4955c06d09e54aa61ba838e9ec70f7c7b142b18406175a152c0f9054a) (ReplayFast.packedGroup 6 0x527e13c949e8b9317e4300867e8b6719042d943ad8b921ba432083ad0b5d546604b83f1085d042e08f810aa9b3536480b55178c4e4eb636893acaa2b09e418b53b98aaa0fd49dc9478a28b1bf41fa85511e2a4064122820d1e760ebc595504d867e4514826870ea9e31904a7855138c2a1c1a7d5c56f0c7a3eaa87dc63121f554461d7837c8b531a7c2d4541f8c4e170ca0f550f843e2a7aa86c3ef0a6252943528510a5874bc496152178412485aa0fd41f0b65542e31486cd269154267d4810ea9e3189ca7855078266441aa82c47d0aa23fb478a521f8aa6487aa81c40122ba22442f2886caa03082419f94e1209a0c3a8abc34b1ef217ec8ab4fed8dd20ed490e928509b132f613c86f708ea04dc65e84ff0bde17ac79f8878997b09e409b8cbc9e6b3cd47f654ff8d9e0d2c8b6515d8dea1ca4448915d111d53f62bb85d11825505e3759416a94b18c4a5254fb8e9221da58ec63f04162c728ddc34f237553e6436882709ed53de79c883ca9eb1b3c1a7871ea9e7223c7869162a9e3170c33f54ef8c8e1bf43159466a9db193c3a054eb9e2e053c78a522d8a6648b2a74c6270b25539e35d828907f21462a72c38b06f90fee09f83fb0a313f9e31d8fe6a60b0fbc98254e39e7e458aa70c33f23694d3619e934c9f1b3e34a08539983564e549cc4289850e0a22a17d42f1121537e05f90b8a9bb47f41ca83d70d01536e3668594a9b31804a6554d78dca1af2a6ac19d0f5d534e79c9110996f13cc65b53ada88a4eb2a68c47d299d504e03080630312504aa67c3f5299b14440ac8518a9731d0ca5c8746a99711f42a98518a9933ba43d754c7828214d4197860d0a2d53160a08f14a98711cc9f954c1806600c415f54bf8a6a3c5aa5ec6cf0a6a40c2a5dc555253948963729224a973190c3a954b787ea1462a5ac3310d5e1d1a9a4c641269152ce3748f989dbb15bc31e81bb1db940c639090310e493f067e084aca963170c8cb53498b864d242c95207826e15348c684f8990318741c183e50c8618a4640853b095a20a4421822d240e3c22a57d1fd072a0f5c33e52078b6e481aa56cfcd09594fb643693eca95707fc8934ccd999a3b1c2488ea2a95313a472b54a784fe050488054a58a621c92a51c23f06c545764368fc922b9528632284630d0117b637985eca93f4d1c9b14f958c323e52a4ec54921bd526e31f8fb2a7eb40e49fa8516a933050489c54978c463032a4ac5331e2d524e3a89472a41b0f8c231932328ca10a404c91db21811a7609b91108d231f5434845ed8bda1a7443687cb0d23224490645ed8bda1a42a48c34926114d369a68872a91f191c807548d9cf239ac2488cc4a917188c1a290d8a9130f64279548783e6098aa42c17f18f5520e98c9066a90318ac01a802f28b93c7e1a681411e3d51fe37d8651201d51f60a0916ea8f71b9ca3cc5551dd951ce3189472a8ef09947185475869240caa39c537069a1c8a7fecffd06d151c60a08ed6a02f154c80b546f9cfe31ec0c08cf8863f0c7c307546d8b861a02a35c15528c951a62aa8ed0a8cf0fbc299910720724fd6241848527ea183aa32c62b08c644c2a31c5c522f151868ed8099012e02a4229545f84fe0d24856545d88c60fac216545b87ae0e52a21c34b28855166072932f028d515e9719196a8ab0cdc1875453869a4c22a28c3411c2d4f8697183e127c142b61ab90aca89f09f407b82fd0575513632485aea32314742a09191241d4ebe4198fc922f146464198fc923213ade12c93ae9cdf39bc38c8eb6a8970f641ca54499e1a418241bc841106d50f628e943d22f1511e12a86390cb9511601a80330b3551062ba9440a75b4eb49eb544386ae4df2a20d10504fe11fc7cc93d7027a069c83b543f8dca133aa1ecfeb1062483aa1dc0bb011150e62db91969faf11d47eb5437a4c642da26bc2590c72135aa1ad3c70e7635baa19d285278d35f660f8d7f081235f2a18c3ef085d50be4078496a85b050410790b2a85705041a48174a853170c8e154278c8e0d8aa12c6ed20f1508e0239077098a03a2a10c1231fed507e9678592934f09544d3541d9f1a43f2a0dcfc72833181435e45df84f21b0c2ef4fb18aea3ec27e3c2811f8d505e32585aea82b11cc9db45df88e6177aa09c02f006205c2a08c52522f14e7e292939ea16709fc859540f87961db2a06cd8d0636360aa05c65308a95026103920aa80f413487545df8dc2177aa02c13322213d1e79c8feb06723d1aa01c045008e16d2a00c25906d53d1e2928f46a7ff04cc27c49bd84aa26f29fec18d03a5487e372921ea7f7193c91853f981a203b29fbc029005a126a9ecc62f0b2d456e142835522b648c29c9c355272508ae9ec822aa76f15bc9db5379850e4de29fac211041a00929f9c6f704f241843708f3ea7e3082c18953ef8c3e16029f6c7d520c14fae23e86bca7d33fac79c8f46953f148c54f42898512009280cc65320314f9e1c8842aa7cb1bac0e782eaa63b18c498e53e380e24f8603785da8fe31fc432c53cb8ba64eca9dbc6dd10d9391e32486e30b6132f637b8827105a21b43e585ed062d32d67238e49091e32d265dc523276d32de65d8cb71979338e37b81370a460f949e54c679b5e319c0c08ce292bf09744af53df84ba0daa9a8c33704124d429c6d38d028d3b4632883591da14f7604c80970151))))) (q (q (q (ReplayFast.packedGroup 6 0x133a115c6f304f23cfc7d341c78456177c2538ab1154a18dc2768687270a1b5c0e38aae8d0f294c57786cf156e186c49889350d7e3ecc86c888f0666404487e851b222d13b62ef84a715de1b3c55b861b0d7e13b49b18a2a89db177c2538ab10c6e2bbc3678ab70c361afc19c8c0d1d2a43644d88aaf1d1e4e12253c4a70a8e177a253c5df15de1b3c35f868728ee443c2538a99070614a47678acf2ace1374239942e894f1b3c8878981130a51dc2ef87270e961a1c7678acf09d21b64ab384dd08e6224c44888410be2484c27684a715f603fc1cb8a431da651d41b08e8c9d9f177c39386cf0e962bbc36881c7293a15442e88eceaa071374567521d8c6e4872a3bc5df0d0e18dc577861304561b3c57091df243b21f4774875ea21f177c343863715de1d7c44790112ad13a861c18ea08d0f177c3678b0115de186c8ef887d1dd2311c57a822b15b6071c76f8ac8838f192c1fa86d10d4a1a7c2a89505076a43d490e8e8f23460f740e3422b8bbe08ac3438ab1221e437c29f8ac90db61b5c76d8a3f15ea223c747918513991a1e2ef854d28ee177c1158aef0d7e1a1c2908aa121fa21f47749021188e4ddc5578e8f230a26c2a3bc22b0bbe18dcaaf422b8bbe1b3c29f8b0104562bec62388931082484a7dcc6db2a0508ae32585df0d9e14fc580863715de184c55b851d08ea1c9c3a5869f04560974a838fb928ee217aa83c64b156e16dca4e85b1159e13a426e8e3104723a32115cb010c6e274c83f875f1126223c7c488411f923adc27b85b70bde08aa909d21315dd52762db85b9232e2beaa3bcee91001443e36c949c997b18dc3af45df95de32f430d85df0d9e1a7c3a9864f1dda420ca3c87410a76443c5528abf0a56477ca00c87f2349443e29090fd10fa3fac8878aa108f613e409b8a5306ae44f680089b0a21f148485a8f4714b60d5c876d001137141162a0913c895311cc26e84a89f1b1a9488944a98dee09e407f86e1095132f63678ab70bbe1d4c7c68ae1197a41fc8418acf09d21374a3b4f8d8d9e1d4c2ef869f28f132f63678ab70d7e1a7c328881710ea1cfc5378a430a7632f43709083159d177e5778ab90d9e2c1c2ef8a711f1a2b8c2928b030c26562c09990b3041e40044ea4f8d8bbe29c4352911315722bbc54d83830d9e2c1c58190c7110a220c421880f1e1216dc2dc8afd232e2b4426e910e90cb3e348ef452f8a5e3c24822870e8bbf1b3c5838ab916062bbc35283391fbe221443e888910863ce47a3876528022b8c4ea90ed0bbe2a6ca8388648bbf14bc78485b72386465c52285df15a143b658186cf160e2bbc19c8fdf110a21049098afc95df1b448768af12b3a28e45568aef2b22221c3b1959b138a0d6429591a5258a2b12a4bc1332b2943b63688aef0d7e525c4e290ed2b07151c8c254978da2525c532959d292228e2a4bc6d12b3a28e457786bf0672525c4e2959f111e4044ac1559fa7063fa45628e8f15cd560e368958315595676ace86d12b3e566ca2f89c4ab3f1b4457786bf15e2567c43e90eaab3f3ba49ad549f8db6527aacec6d115de1afca038a64ab372bbc35f9599868a43ac12a8ffeab2f1a94acac555296d564e3238f66a1930ce489b41c78b6a16bc86481c70bb5564635f90eb15dd563e1ea81fd0bb5563630a91de9fcf00fc01e8fe6ab17477c2a08f8cab1351f439d95878d4e1a941a48141065e183428c55858c56523aac1d4e115dd442e2a3910aab03362c70f957fa7a2222a499d111066e09544994aef8da21b3c577557d817602a29ffd16f1f924ffaabdc3371ce155e623986d904f221aa926c5b915dd170692685c0a40312b49009174aaef147490755758c9e113aab9c5452ae30d1488151a58a8a4692ab7c3f50aaa1442ab6c83310623f24774951f0d261cb2ab5c0c704d955a636090eaa5830f7c96055678a861b648105565841a406286fc53f21bd558e13886cb10d53f0629f8fc0aac314fcaafc75f1db6223aaaec19305d543a687484faaab71a0434286290e9908ce0f9819304660742aacc3d9006a010405e8f36aaaf365c6d48491194933d60be8cf481e3046c06880f0aaab0d04722555387d6118c21455518abe38f2a38d5390a6a51c2812c4630c8a4092770c20f1dc1553e2c1904521f95536067876ea80f501c830554b87ca2152aa4cfad247a16c23cfc1dd0f3d53f62ba94fca98f0d34a63548f8dfe523a80cc6fd20313d9e37e8f668d0f14fc343546d8c4e51b28bac6c722e93f9e36b8fe6a8bb18aca2e4f098d8e3c228cac61f232920fe3a4883eaa7314d41a68141065e1a9ca9c887a837b00f40de51d983c64762aa3c6ad0a215516374950aa89b1b8ca26554388c6113aaa0c45b085d4136311904c8e871cfc7b48742a90f08e4a43553f8c5a5112a9ec531260954ee2e185969993123466455398bf21c92a9bc751218554d6786953384160c3aa8dc6e92a355126a24888eaa630dcc1c751939e1a3f248c9552fa7823d3aa96c64508a554ae22d86808d2f1a5c84c552988ba185c32e546d8c8251b290cc681085216dc90c4ffb8c8a3fea8c9d19309fd549e37b863f04162152a92c6cf0e41540e13c86f70a3a14fc23a9502a83f1904a0f552381fe2b02738c8251e1e39c2a90c60d049903c688e80f0aa3f14fc84c479f83161e7c0d1551d8d2e13f2a8dc3b509b1) (ReplayFast.packedGroup 6 0x1a1a253c3e30bf2186c1c1852f081e16dca95438185f2035419c8aef1fbe21f4352949729a50be609a8aef01aa186c35282f914c2294cab785550a56477c44288871112210c3b18765234a296c9ae836b0a660fd428c8a53149a45d40ab94eb299a086c60f42f981aa04d4577861b05f22a9429591df110e1d8c8d28abf25320c5e80089be85f30504acb427ba1fa220c4078885045a11d41c1911b263e157c24b413581aa14845778135026e50742a084f90d362bda09ac13501aa148413d8a53253244f213dc13501aa071c36886a30d424b1413d85410aae446c52693230d0e0914837427b826a03540e38aef0da21afc1ab85410c3614841a2870f10fa3fac25685570d0e40044d141358a8203542908ee30a8203540e386bf0d4609ec5298345026a400431583eb291e26c213dc0d504f642d452d427ba8be035476d8833234a43b209acaa1210e29ea06ac6cf026a29bc06a8317160e1a7cac49478826b1b3c06a84a713a604d42a28acf1e2a04cc49941358d9e0c5c58381c706160354253864315de1b443528135159e154c912835b05f2487c8ed94eb156e09ec6ca42f98586071c3678317160e190c06a8acf244a154c368828f0d4e1a9434f912d07020444098812502560bac6bb84d919c23d6c26680cf020236bc3ca81ef0f9e0be21c0d12d038e1b3c18b8b070c86035491285530d4a1a7c27992e321960f4c6d78afb1b3213642cf82df1ab109ee9168383153104d63678317160e035455b8aef0d7e1a942aa922d15320e0c29485df234a203441940d58d9e03545378ae1156e04d4567854b026e11d42e041358d9e2b8406a8a6f026e2adc09a8541287903563678ae1094e071c18b8b07156e2bbc36880d50a8204d47eb8a990aae1a1a09ac6cf15c2071c18b8b070a82129c57786d10d4a136c55b8ae10a3a155c343943f153214e48ed8ea081ab1b3c25389d3038e0c5c5838ab7130625fc32a8aef0d7e2b3c2768355148603fc370854b08ea1bd42b6851d09ba41147eb8815103a17c47e4880d10d61e7441a917910c612ac06a827b030e159409a83e707021d5404f880508c113b656789d3156e13a412a84dd2b01129e3678ab709da29bc2538ae1026e11d42a085c18a3a13e49ea882c894f13b40e386cf062e2c1c3218981130a1b4435286a30d3e170480e8ed1245a1d1c54c87730a8a2b3cab783f51e2a53ac8a294cd02ae04ec33784a72366476c6be47738d9e2adc18b8b070b821a949168a9915de0e0c7688a4309da29bc2b686d10d7e12a456794eb1b2a46cc1ba94cd1b09170636783170aaa2c1a2c2c06d239d13b6367831728be2c1a18bc1c70d9e1afc577865512fe260c55b84ed0b822b842a6841315321614537831713a61c9c4c089850da21a8c3509323042a084c343877308c60fac322862b15de1b4435f86a30d420dfc8ed8453262a1a042db9185204e4fba3b9c46307d6191431586a70d4a5174214816902ae4f74229855909920ebc8d5468788c60fac322906f089e4f748ed945c8b831b3c2c28a6f0b822b3c2a895868b831b3c57785c115322adc1c186bf0db2153c3968891101e177e29484aa8b831b3c2c28f8d14dd161636783170b822b3c2a786d90e5a16142ef8ae11122203c0e386d10d0e14cc0e3846307de18ac3678ab70d7e10a4395c37f09551a1e231864507de18ac28d946528c210a22efc6cf062e1704567854f0db21cb44478fc9156e11cc0e385850c561b4435186a1026e45e427f851b24191706367831713a62adc2e08ae10a9a04dc343872d0d2a45fc3ec8fcd0bbd1a1e3678ab7111e3f242efc51d22f11706a4a85858d9e2a643678ab715de15b4276831713a618fc30e8ce315c214a435f83832b062244447880f1e1a12ac5678f1502660cdc18944ab88e61a1a24dc0cf022645aa18bc1c7062e18ac367849b14de2adc57786bf0d3e0fac231861f0b0a2b842a68137225e1f5c3ec84ab10863f342db91790b02146c9d845858d9e0c5c0e3849b14de26044c28585280a53ba2c2c6cf038e0c5c2318aef0c3e0fac315849b14de1afc34f87d7108612ac2db858106fe4292255c7cb112e1f543e485c11fd22bea18bc5470d9e2bbc55b84ed153218741c1849b14de071c323898312fe26044c286550d7e1a942098ae107ea12ac57d86d70c761ca44498891111e3ba4421880f1e1a16140cd831714864de42ef8acf08e6444409985170a361a1e26e84968bbf0fd478a85511e2e04cc595851b06260ebc911872a862f18ec36b8729111e3c3413c8f43062e11cc0998f15159d12ae3678aef156e2a6424d8a6f0de6071c2b686bf0d3e12ac4218f090b6e470c8cb85c114862b3cabc87c689571b3c5778ab709da126c537856d0d7e1f5c40c85df1da63a3c1cb8acf066e0c4c36c847309ba12aa2efc6f31486541436d8279159e11cc3b945c1a386465c82a8a43159e06d4134449b8d9e13b40e38aef0d7e177c24d942d15c1126e55b8a99130625fc32a854d08270f9429184750c3a0e0c379856d240212b47eb8829104e210c1168855101e3c24209840f0c76126c0f483cb016a046c2e045df841e071c35186a1264513b63678ab7040a17a42f784ed15c211d4104820714de274c1a490b3261204cc521854d105613fa276c6cf041229bc1a486cf041229bc353820521b5129e352869f2736)) (q (ReplayFast.packedGroup 6 0x15b43638a9f142a09cc436889112ed2a7e0dd90ca92ef06ec5818ac90a864702134c1bb16062b242a184e91e3a1d4476441bb8bbe2b6c2aa81bb0bbe2b6c13489771e2d273623e8fec84d3177c56d81bb04d22734ab785df12ee2b6a4e6cac90bbe2b6c3528505156213a478e85451d8a14a42958a951602427c87d42698376177c56d826907ea14544bbc5350ea509a62ef855515b506ee2ef8adb037627342aa93b9212e04cc2ef8adb0376273432890171592151443a8a3f01fe060c3cc8f0d226e43248c48333160214d498841bba10625dc3ea87c90bbe2b6c56494790dce1b8c51f8af5037609a24bbc5df15b625dca3d8a3e92ef177c56d8fa102664ee24b9c123139d177e77185df160614fc4b9853715622a5490f84ac92e7177c581853f238225cc53485df1dc653cc8658a1492e7177c581853f1dc625dc4b9834d165a2bac54f89cd040e388c50a86c91562104ca498a949c473b8c1a685df1e852a7e771834d0bbe3d0c7719453147e0d342ef8a150ea20c0417995548bbf3b8c8d58a69069a177c4e6945328be0d5c51f8a1506020bcc1a08e3a8bbf15045588ee3153e14dc54a84ad1fd620c4413880f10521ed4116851d044e46ac534834d04aa189413285df1e8a2bac90083832a1e386a2efc22704ca095429b8a95069a25e44ba87110e2a177c50a827f107246946b48e231592053c39a8f988bbf189412a82070d964d9c1a08aeb044238640cd85570b362b241bf85de953f2ac428e82271dc646ac534834d153e2a5498e8a1504ca0954a284a9f95623b8c8d58a69069a2cb4575851d0a8212b430e920107063f5c4148f1d045a2b2454f8557043e39ea906d29b0fa24d9a8d5cab124462ac423a851d0a823b8c98e91ab241a04dc27c520d84122854139882d0f960c52771cee30a7e14f4581881d15913b8e7718a15160214841a3915311121d943a98f8f20023ccc9194ee3960214847718a69241a517c8b4520d8a420d147c74ee3960214847714f8f960647047c7920ca467273443a8a3ea4474d4454a521f9f9a22548e05213867e082431f8476a41b450c38550c986b228fc1ab90c914d1452605490b9229147a63278458a3831d7c41d872d1fd218fc51f86d915ea27347478ac8a3570ce419a8b01263a28528d1c3eb281546762e194daa2ff0f441db516b8d1e1c2289ec6fd28321462897c0d50dfa11f42a986e52836532a2f6c4730db217b2189c20b0625443e356850b0e7d43f60e69344a1c30fd428b50db869e549220ac0970861104620a85e1082143662bb85750bad432e06a834f20613ece30a8637160b082419f847788ee3ecc3478b049f673ecc3448476a14b18a4a7a50879f9a225441687cb05f1415e1018304a04f03548f781d103ea0ae27ddc1fd03593e3631f903d2b321f7c34491e89f0f07d45934f5b81aa0afc15d81fb224d3b7610382551db93d0e06a90309e7f3fac7748f869d9f086c5854ea19126066c42191749d2b01fc0124d7d8dfa4faa688c20928a9338e32a8750987b13745684c0d81aa00cc01882bc95ef03548f380f513ea3cc2577c0d500ca00cc0188063271516c67b985b52b1e16c24c1c45d0c2e511a4bfd1c106d524ce1f5954290c7190c1ad922490ab1cec688482b8d4a55ba40ec753210520661929232902b36346d6873b1b5520360c782168f9f0dfc3e3c42902da10b23cac7950ad11ea6714857f1b850c4e19c83128f2b21fc87e47738a4a43f2350c33921b11706322844e8b0315a405b80b5044915967f590e084f70ebc22741c78c6e3eea09ad02528ca419c0618ce881ab03540e38aef0aca3f7c43e8ee9026a1b642a1872c826b09ec09a80d515de071c2b28fdf10fa3ba47f58547107616043508a5a84f704d406a8aef038e15947ef887d1fd6186c35f827b26c21a842b285c104f61afc57780d50c36071c9b08fdf10fa3ba4623813514ce1b3e7478a248d4350b4107834921664c240998a2b282228d22e0c1c70a8e160606a8aef038e15947ef887d1e723ba417c413581aa2bbc0e385651fbe21f479c8ee9026a13b62a382f8826b035457781c71fbe21f477495830d9e04d43a680d515de071c7ef887d1dd23fac4d8899d069209ec9c18e7f0ebe13b42a885e71de226fa276d583137109ee2a381c781aa04d455c8aef0c36477c0e3813504f62a6c57780d50c361b3c35186a1110a1ed4276837f2646517410280910aca0894129874d20cd15961a280d48933137424c44ed826a1afc55c80d50a5622144218aef0c3616042db827b1536071c367874d0c5640044ea864720ad09ee06a8135157214ac57786cf0d7e1a941c1874d10ba0d1413d888315c6203c2558ad107ea3c5478b8551029e53346c344cd840e0c0a253d51b076a43d48d181051fe10e062928ef11f9a467217cc75f0e5a17a43d44135826a0e0455280d515de0be419c8fdf10fa3ce435283390aaa0fd428c813327e244dc4d8946914550e0606a8aef05f20ce47ef88890eca221c3b18885045a210c09a81c70c86186c36886cf0d7e14ac8d2836b04a60e0455f84cd150e14e41c1852f22ea129c2db90830aae13b4337844f08aa086c8ed85a1187913b654382530d02116c10d8414899b035457782f906723f7c44387630a56469409a8381157e071c32186d10d461a8423183eb26464b142ab8455048a) (q (ReplayFast.packedGroup 6 0x15d42bd81b0980b0d945e44bef852e06c45c649f593ea2c5c6028b8d17de4de2602c5750af606c40e186b901d61a8c5f782ba93eb052c5b745d58aea15dc0ed81ef03d62fb45d7867907be17520e1cb6f13ea2ebc0e1814d02964e125f7c14d16dd2f7e11e90b893eb2fbc5ef41c383862c5c5ef89f5175e2fbe0ff80cb04da19ec5f741c396ba2dbc8d78baf24de51ec06881c30f0e03b4147829b180a2e32937cbdf005e046c0898be716920f747e781fb171a058410c8bc8a35f2f7c01780d103861e1c0ff91af01da046c0898be716920f747e751af8af615d49ac8b8d053651ea5efcb6f17be2ebc30285f513ea2c5c0a590c902c62fa42149039151127d62ba857b043627d45c64bdf97be2c5c5b78f8f24de2e325efcbdf02c22dba5efc57b0aea4d645c68bdf03fe46bc0e1878701d617f430386b90d462f2415f829b29c201fc5ae80d101da044c5b78b491c460b0412854e18c0a17d49e6842902c62dbaa69d361295705645f44bdf83fe2ad45ef547782464ecaa08c5750af606b2937d379162e070c84b8777029a05945ae8be926c24b1a84bcbe5016202d45928b17212e2dba0e1c1c3235f48fc1688bde83872e6c8d78b4902265044014803d28ee1da40e1926f162e02cc5d794ab16dd49be0178b9b235e2d240899411005200f4a3b876901d61adc35c9505175e02bc5b78b25008201f40a5926ea8ef2d241dc94d3273653dc5f644d387721aac35c86b10aee1a8c5f383bf09a651daa69c5750aee53828d7d1af29a62eba8d7c5fd0c0e094c8d7824d014a2dbc0918188a35f46bc05580b3015e2c5c8d48b24a35f2e6c0ef8bdf03862e6c01e80290aea15dca838769077246baa83c60702362f9c942835b21660c02a70c2b124d1534e09193b30387070c1698bdea823077c0f18baf29a62fb28d7d41105622fb20e1c2c3173600f43d3879100521aac35c86b10aee1a8c5a48113019e040424e9505175e077c8d7950700da02aca70907d0ed22c945f182290732070a8d7c113019e040424e86ab0d721ac42bb86a300e204c483e8be7235e2f8aa70c6ab0d721ac42bb86a300da02ac05f907d29c21da2a83c18916dd54164f28b6e965300f40f18768836b031c0da82c5243e2d220dac1b51f1e222c5c682f10d721a8c093812116760af4594829713b553de1e08be3087610fc5f58181164953865f283bd17c550461dc94110782536e8e08be2a103033c84054d38aea15dc9368beea93b0ee49c59268a92f19ec132547b82c22f2284bc6050bea425c2d05477a0fa2f8aa34c5b902855186020804504a151462bb857b03e60752a17c12f111550b65a2817b163d5076018857b0af2021406c8024a83715dc2bd81f703a92dc65b88b630b3e2df2a0cc3fd0725502ea058c1285530aa46025411878e0f345f3523f8aee15ec91f540b974e167c5fb540583fe4e72928d251165d4fbe57f8b7ca7d709341b151558c0e1ae48aa53dda32a53dc8b153d587c24b8c03790d8a7630f849c5539b84063c729c5c20121b14e1658b821d17914e0e0d68afea6f3087c5e45361962e102c5f2535d96ca08645b5525382ca2dfa5a1d25316854cee12a89d4a63f02ec7a7531b96ca3b3c5b0531183ee074a95cc3e121b14a06090888aa4b30d1419b8a72a4670cc41a8522380da01ac86c521f824206228f4cbb11722086c58c51e183ce07ac5c251c18aee15e425e83b6a357222c5bf516d84362c5a8b4c3d7249d455698d832ea1971aac35c85770af60ba44388b2895ff49645b04af395fe2bca20ac6050bea1052821c57b0af2410a864c5f50d4605840b18724a12f058c2144bb3972a2ecc10d8b1a97872e545e182971685410e59590389fdb195c5d94fa18d561ae411e823b05cd3e7e5b58b6706ca2d927c7c5750af64d627a1cb7d25022d925dcc0df17713c8632583b526893c761ef90d89e0b17ec301867e9dc70354a60916c9c47031c9e44d5187ba3e7a612cd511ace086c6124d998be64cea459c25504ba22ca604c3390e192c0e29488f696031b9423e897695d70fd48f44adb8c9e0fac22c4ac98c8a011c02083eb20852ac629588f6953f19243719402952b016c02f84ee94d319142fc84370cf928566d7859f1b3125fe12c897f288d133631184cc92f300cc95c49778086011c26c49758dda0a1c35e485b8abe36223a5d2930111177e3968f0f1e090c3624f84a31a2d09a606b915483770fac21093ce828b15042a38ae2828725d44bc85df15b606ec5348143152a51c48f0853316021d4c55884e9159214ac42d4143837629a42ef8adb12f225d4a3881450286177c56d8b010a5a0d141344145828a050c0dd8a690bbe2b6c4bc897528e205045808fc50a5a0ccc7c7835722d1050e0a185df15b6151478a8ac8828b06ec53485df15b625e44ba81450a7651c4a3e8b01142a14b41a382698aaa3e3a0a2c1bb14d2177c56d897912ea05049c34143837629a42ef8adb12f225d40a281431092151c2a28b03159211f43728f2128f255bc6be87110ea506ee0dd82690bbe52fc56d41bb95622c04a70887d1dd206ec58191c10376151c581426983762c0c37b85df15b62b2436c8269156213a478e8473153e2c043a591430a5630244bb8ec71122223c281886d2022350418691b4953f177c56d853515922ac423981bb16061b6437b953715d6) (ReplayFast.packedGroup 6 0x51c80b84ef128a125607f8031006a151426e8b4d1922340c24a84a884a30944498806300ce13cc0318061006200d40c495568b5f348c2488c9488f314743974251801e24c4481824b11d609440a1806300c20194033875317de176c4ae8479128a4b1478a9197031225444b585410b723d7223ccbef12ba1b1c2b694c28497003c48182510286018c03280671da20d64125898117de176c4ae84f3238625ac2dc8557128a1374745424b849609463a48981067246d4361887d280e23ac76885551e8e2542007c00f126107562db85991251003e0ea834d130207544c3865106ae083c00794b50aaa261c0ea800f22b2083c3288357296a14ec19886b9069a0ccc12591b510fa3faca0985390c5651fc1f18ef112a1003e1a6833306ae255c328820f0dfe018c030806500ce04cc0a0800f08f21d1440b8f4b0a761aac12893a108924a4c3088c04801f04cc03280630ca20d5c1078061001e019c4a884750a4a460c43e8feb22f213f429d83e322ee423c3728f4b076e4e84227867b04d907564c3835712ae083c194832d20161ffc3578133028214ec0ea862312b1092e380875283ab26043288061001a0194033874917de09b42ed824f0496112c2d781d4980b26044acc86512a1255e373828526120d5c031800b00ca0d2418482e92532042242bc56d10ae1ebc838494b8dda035413e8d7c9273256403a89571272151c29d8ed107ea15144a58f151e2e14d423e8ed113161b0c602922d12453016768898b0a3604cc3108141299a24345f588df04e60cf486a870e9273256403a853b1da2151c49c4bef8d9a54fa5f6c34f17d51f6e3ed916292af256403a853b1da215042a3895697d7035413e94c092b314ec7688041008e151c79d83f50a8225625f4c04500821834300825097cb0f3ca9846a18c461a825f1d35d16c12f7ea168b56973704bc5cd4b9d9e2e2a225cdc0ab031101460938188809f0144027882f0b7d2d8e1ef8b9a83d3076c0f681e916c527d62ba857713e906be2ba857b03b607940d78b9096df467c9634b638aea15ec0d68b8496bb02f45ef47b784061eda5a7d17306bd2d1601f803d1739134e5b78bf2884f18142fe845285571cec1af41bd8cf61d4a0dac7190ea5062e0c58b5d0369062e5a781b50aea15e458f92d722d22f8c5b08b7303162d945f285750af2499c767418ba6ae2dd45b985750af2062c05a8b0b24ce15845bb418b97c62d845f38b63031602f4213935716ea134c5be8b73079607a40158041006a15ec2bc82ab161601f401280d7168a045c0de82c3058a2d9c09493b285572d8c01e8b5716fa2dcc1e58b6103d200ac2ba857900f20aac3b4877725da0e4a155d35716ea047408b8b67168a3e14155821f16d5109e5be8b7307962cbc2138b0b016a2fa45f5811902362d9caac8b7497d72f8c5b08be716c600f45be81e9005615d42bc87690eee2fac5ab9419258d2fae05e8bdf16d92fa62138be32635109e2bc857507262dcc2138be5a6ae2ddc2b08b7497c745a47c785fd0bea3d0c5e4c68102852eee1018f74967315dc59c8fb6977317f42ba85f50aee17449c58682969f06d48b481b5013a17f43028b4f08a52ebe089954c973715d42bb8b9a870b0efc1c24b9b8cf23f625c6c2d7247d2dbe60184a316a12d762c2924e96a7304c7f68bfe969f15d48ed4b4b96a62d3c24f84a116952d3e5f884a5169d2d2609089ce96771aac35b8043008e13522eac6050bea1a8c2ea41c38aae1d320dac1b51676070c5a4903902922dba5a4c1b51676070c5f486050bea1a8c5b785d582b6057421885d4964b0f7492e4b1781ae4a324fac6750ba117563928a8889a70104a0e41c3836a2cec0af8b6e836b06d40e18bbb03d6079c5d78f8f171906d626981c3177604640da8b49019e27d407690970ba927d60e18bbb0aea15ec1478bee8bab033c01d8be503862eec08c80290aee15e43c2878b0f1e3e0c1dc9269077a2f8c1db849d02020b0c162941b173506d62698be503862eec08c8029008617544fa878b036a2ee459280390ed21ddc5f58b8d052e4a3c0768b5d019a2fb458b92f3043e4d84a558bc897db15ec2bc802f1d292fae2698be5036a00a42ea81c3177604645dc8b2500721da43bb89f50f16010c07586b90af615e43518033235e0a3c15d80ed019a03440128b5d00fe2c5ca6992f2977327d43c5804303862eec08c85750af62fac5c6803317722d7406880ed051e06c25f5c9f50f162fac5d7804303862eec9478b5d177200bc8b64beb8086070c5dd81191f1e2e3414b928f01da2d740668bb900c64cdc7d08106836b070c5dd80ab016e02c405a8baf164a2c5c5b781b500fa2e6c11d80a893eb134c84b89f497cf07cc11d8fd093eb134c5f285d503862eec08c80290bfa17d47c1803f007a00e45f18b9b164a27d403983d51fa22fb411d8baf0d02195c0a149f58052134c5f285d503862eec08c8f8300722c9401f8be32382112c5f3855f17d517561dc83c9077a536c5f344d383862eec08c80eb00521ae435185d513ea2d740688c05051e0af40768f8f0f162ebc9378b25007202bc7c18b6f01920624097812109a549be0e180eb0d721a8c60282bd0aea15ec05f8b6f031201bc0d64c0596de070c5dd80c9180a06d45cd9451243e432a602d1af171a2ebc8b68baf03862eec0b08c04a35f)))) (q (q (ReplayFast.packedGroup 6 0xc63618525214e4e7a017c01d07e254649228430801b00b420483c321890026602800d120600bc1038255107e0d140048fdf12b90026004887d11123ce43b2830f06ce09bc1788c0c805f00bc0198035001203542cc85b708ae189c577820704aa20fc1a28623001a1bc447e88f30c7218443dd88610d1640443d884cd0f8a1c32017c033006a002422b862704aa20fc1a28623005e00c4a03870911ce222413e87650ec23032018c033006a002422b8627228620fa017c033006a002406a85990b6e095441f83450c7218443dd88610d1e54d2006cc910011002e306842c80130754006800912fa00bc4c58615001622fc03391c7110a210498994470b6e07544be802f001622fc12c806100ca09ac019803508ba1d3c49187a909162592004c009001a2442004c00b00120184054800d00ca09ac0338063006200cc0c48c991abe315c7ac8d4903020a5c66982c11ab5019e0ea88df0c9e0a7c004800b00c202a400688d111360964032826b00c6019c0c48d6b1eb21cec2a08545119a232c2d6949508dd0a7e005889b00c20034468825900ca09ac03181891abd003646b81d5130e00cc01a85a3053e01940318309107e1ecc4b5800d0016074c45c895d0c361f3447588b3230e240a459c6e706aa413a3d9c00b11720d0c5f6895d1fbe22143da93668b47002c0328063061220fc45c85b70b461ecc4ae45a3801622e4362800d006600d4032862717da166c49881d312d61a7c35385a311d60b9c1aa89030a564d3241fc981005f002c82c800b107e22cc48e890d005e00cc452ce1b1866087c6e1483f921a00bc48e88a517de1be4005806300c200c4004800d00ca019c31486430d06215c41f8f1d0bae43c421b860f042e0c940c4816e923b2fbc4528749121a255c019800b00c2019413588b312ba4c0c46b490d869e2432488c00b116524361a68903001622e45f7895d241a235a461c3e50a3e411a457c28505dd22a6364917c914b07545f78965115e22a40d088a4915f07545f78965001622fc1a7834d11be483448648a983aa002c45f825520b200cc6dd8341114b255c46f48578c52190c33f44038a463202105c61f10ad075603288a500ce07545f785db180a050c4ae88a912d6082ca4d86d9232e2512105c1d517de257460288930f6a082c481936711ae0d2c4ab420b914a050c602825903aa2fbc4ae800b00c201941358033006a184c44988411d6e1ea44478f0d0f6a15b4105929b2a4e235c4ab83330e2e100c11248a98c2618fc81f8f971fd107560ea89808c2300cc01a94450b3218449bf486d81aa3cc23f4d49b080b09543f4440387c600bc01a8719086222a4202840310d922a61a788c2914b22940ea898111ae0d3c4ab48a5801641646028255040e18fc0ea86f300660d0445286d713021be45f7862912ba25ac30f920d034215dc3208857120636ec6de83e30632183a452cc0503aa526c44987b526ce340c4c048a387063a7a0eac1d51809122e019803527b1075648e863704ae075424595830c2a00bc01a8893111e2104808865d2a26116c28d842a89171afc36186c115de24a20eac91d0c6e228c30a8033006a224c447884120225634488845d2126122c32c86bf03a9228e48e86150c6e002cab3958311462294454845d218e221442086590b6e002c2a38c47232e22ba48ec91d12612fb63138bec923b050c0178035180a4454442887d10863ba4a4d8fe912d61b644a2945d232e52c448e85b71e122572602c00b11712fb601980352a752ebe1388c0489db3ce477484ec95df00cc01a862f0b3525467cd875e927318dc32d486d805e00cc01a8dbf185e389c10f87191c211cbe29f90872a3d14be01d8bae89171b04849429f8c4e165a005cbed12621b0c005806300c20194033834521d621f47748f39053e24e4297820f05f2240a14fc00b17da24c436190eb11121d9444187c1068a188c379806300ca23ac18386db26c6240ca458aef0bca235c3978271053e0d9c4368253091630d2297cca90286002c5f689310d8643ac43e8ee91fd60d143118c4712d615dca40891d095a254480c862712ba14bc2db91c3107623aa654c00b17da24c436190eb10fa3ba4031806100ca019c31b87bb1fea16dc47591c31272311c4b54bed97da2602648c34912ad2fb65f68d031a96068448e834119523244017803526ca35f6a2e81429a97247498e88d684571b6c1154d0397de2572654c93100c600c4019803500ce3734654849109e637425f6c98117de25745f68931070601940318307006600d4681872f11ae06846e34d03806200cc6814c35805e00cc01a8dc7186a086c7034d03869e0ada5f6c93100ca018c03080671272340c5f68bef12ba235c4a881a12401340e5f78bed0a6a14a4019803512ba235c1c181a11bb532461a68902991b00ec8514aef84fe2bba62ec1a12a9d073e89c82851d1e073c3758e6498a30fac2184c058ada40225f5c21d1b812d363b3909c959b1884855495f82fe05ec670495998ca05f4628495797d64dc23a2cd4b053635b2397c8d705e623aa254cd1f0e76349a24acd1f18ba3362128c5b727b9092e64684f8801f0cdc4af400b930e24c400782510952018c033824b09e623ac4818063001600240838147092a15544a284ef8dca2b32254c65100c6002c004806710ea24c448188eb020e) (ReplayFast.packedGroup 6 0x4a92201c6c708051ea609687a8870b00fc1c248df84fe3b8a46ec1271115235e00f8af6919b14fcab645df8c16177a3e6c08b0f99231637f8ee0917b15ec4ba48b98aa22732458c54b227522ae06a8f528007044c00148a781a249e2450c3bb25b1018e1fb806280c3035403041cf86a6073a277c55309dd215e3a48856913b11fca8848998aaa2baa440c0d5289d21ee06a91228e630354882470581aa479a369c0d523ed0ae606a82b8857f035415f42bb81aa0aea368c0d50da51a862a98b008cb718ac90c44038e92100a32cc0d5276917fe1e091d88bc70d24a5345df8bf6430223bc64526310eae24e91c4873703547a842998c4e4d22076c6192415023636893d6801b1814046400580120f841008fe28007033c07640018812000c3bc809500020014006426786ee4b5a111d2871f4906e606a8f7e836f4044786827323c6178c18740a780120504914938681430d2c98440378082011c228853b117e2624050855907ea114c99c86030c8a192c01b88b512822bd43988891111e203c7869011014e25eca9c91bb11fe458c46940a7814e06dc361892e836f424c48d842906fe12ac49740a78a5624ba01bc04700821144050855907ea22fc133842913124ce422986030c6600dc053853b188e224c4479011044622442f888411f121b5c00b805f072206dc4a488bd126e3cf430c8257037217fa0dbc6cd036d099e0208047117e262422880a10ab20fd422986030c6600dc053853b188e224c4479011044622543b188410dae15bc00b805f071a099c22e86170ad2196429485b70b7224dc850892a84cf245449089132a7246ec23988f5217a2312111d58d0c2a1c2419986d70d4223dc0a0887a814f26240508047008211442ac83f508a6192c49f9567111e404411180a712e1088e4c4804700821144050855907ea114c325893f2ace224c4209339116222fc00b805f1306246421481b70d9a0e4201bc9890142011c02084510ab20fd4229864b0c064ce445f853b0d7e1a243478037116240844479011014e25c43928333163a54e453340a7ab1a24b201bc68913120284023804108a215641fa84530c664ce429d90211126210401b88ab014e245422e86171fc9029e34480470082114429d89892042223c80886bf014206dc4a4958d124900de023804108a214ec4c480a10ab20fd42298603267222fc1118689204222543b1888f202200dcac6891308ba14b42b440378d1240844478f0d006e22f4a9c91bb1142458c44e40378d12408444987b50d1e1afc01b87252a7246ec1998b1d1182220414c80a6806f248444c845d006e14a449b42238d12011c02084510a762624810889310821ed435f80a10ab20fd422986450c66180c99c88bf085e02440db8267117a186410382570446196c0cd85b70b7216544b142678d1214ec810888f2022224cac686150d8a0e6c45388c92166081c13388f70e0a11da1cdc68f0d1214ec099850b1172177c45341b7808e010422880a10ab20fd445f842f2672529402080431e3e05540b08361092902860508f1712a5028605081b70a3e147448941b781422624020804708a214ec1d581b707ca0e6c48343ab8082011c45f88cd11960eaa466c05b00b20624456c74d1b591ad668a817b19110e6e09b918d208d06de47a8137240e46348a586b481fb1ba4a0140a18142011c02083eb08a6192c3198603117e10bc99c842915923c5c4c486f308a214ec00b805f072206dc4a788b515ea24bc23a856f0dae1cc4ab08891111e3f2478691791dfa04cc07e88fe836f06dc449875e836f10a400b805f072206dc4a6892d08ea481cab088fb12e20e661a68b2c836f1ed4214801700be0e442178c47111e4044133958d036e22b44aa8b2d066647ca133c8a710823e2402c804700ba099c30c82570bfe38ac0dcc59f0cb506de623888f1f92224436b856f0de6437c23a9179240e13dc09985ef01fa228404880fd12122cb412b8333272103f60208043216603f40b08d2481fb2cb419790e711b9028678b80a101f703ec290851d126d03ee493852b12a902860208047117e017c021805b119a2b243a84037808e011401b8041008634246ff8ea7190a03ec07e81b9036e0e641cd80a11d59234602c80110135232e02d80470086017c46548cd8e3a232e34f86a51f4522fe2f985f908a522e6792814111ed226e31691ba9097016c02c8188907f15846d047cd8012084c99047c5977201c48d547bba04a419c10084630c8a0fac227948307aa43623d9d02520ce0804231862b07d6519421480c306fe062ca4782628de31bfc1f584630c5619142bb922f076a523c378845285b70b6c35e47b1889a112430742bd81aa0af23d4d1bd03111d8606a82d306011bc622693148d6b1a4c34d918f0e59172e2e590628d17002496046118afe12444f945a386e20eec1c4458b83f61af415190490b16176c158864121f9166601380b50ed5133601380ad0eb1122e095948888af10d433343f1807e139426e92c2858317ec2fb85f50be60f5c7b6429f80123d0433c85d28507151c5028cbc84df1b147ed41d58052009c60a40a78c325022047c0090d6a212c807408581aa0a0c15f406789ba296a032c14f029a048406f8107169248d404293091e2e051a031c211014e023a030c34b1e6100d618d80df05dd00ce0048043205d)) (q (ReplayFast.packedGroup 6 0x183a6dbc3e50e07147c27d468d8bc21a3438184f6998719142d64c8185f23f34a8f4c098a8e32f2140c28103592bd623e88fa955f472c8c44a5986aa4ada51fcd17235a397251ec0d5069640c24e5c273066a0c3a4d0c52d134121fe2b4887f0e1926de0a78d6a908b04cc4db480399860a5c6ea465f8c2e117432f440f88ea0f941c1917524022714422855f1006103a4e2c383212a45d24dbc6190dea081c31c82570cba21847e4951d06051fc625a84e88d3351a43f891e487ff18dc104825d066e06746ad869910be0ffa4d0c6db067209e49bd934710fa30222f6c6cb04e617b24cdc071224921e67b988791e9923b66148d970812368a052c46904c20294474c8bf0d0522ee31091f9213922e6a01896e916f150c29f8ac090f3170ca74486f90de28343658aac909b177415c828103a11f3e06792788f8b02d49634729909a20ea38dc32f23ba1ae41468c0c836f0cf40db400988fa3c542a88009117117962f385e529f11c1e96281088de34b2c20491508d9f0504640468984ba09544d0465b85f214fc86e463385f214fca5645eb8a7e0be4396875f1f9a46822eec27d0571104e0fc82b8863b1b6c17c8fcd0a7e1bcc28e847509ee179c2f587292ac6223a17cc53f112a32f40a182f90a7e225418e8c4715f61c6c2098ddb0ebd0c7629f8895110e148438342f9863a14fc44a8cbd188e1f6442287270ebe20ec31f82f9206203542ee8dbf1422272c8c445dd8ebe18fc2f4872d0db21b54344883b0df21b3c51f85dd041e4c2447489b726ed1776596863f0c6617744d889b9116e271445d86f108c60fac32d46cf8ebe17a4396869510f10be644a853f0e5a1b6441d875f188e1f6419982f9069a1b3a188c69b06210c7638d831d0a7e22546238aa1155e1cb43af93770c7e3a3c4d847078e5a1b64623872d0ebe20ec34485dd0c7e1c1c4cd471b8a7e225476f44138a7e225441d431d8a7e225462388870e361cb43af883b0db218fc4cd851b08ea225429f872d0d121d7c2f384f7104e203c9fb863f0bd21b6436a883b0f8a0c743e78cbd108a272c29b950b1176288c51488ed0825288e8e18e8f0b6e2b147848a7e939704dc6e0499b93a62bea3e2c8950a7e32f40a1471baac217748ef431d910e0ccc8da87cf026614fc44a8c470fb20be4396875f10761b5436c899b063a1b3e3678a66863b14fc62384f51b9a0fac231831d1b8e44e4ac28a3d0e3240943e29066863b3734315831d13961c6c38c8ddc863b3734564862b0dfe18fc6ed8f6f0e360c744a089b8933718fc29f8cbd188e2bd46e38a231335265e532919513c51f3e29f8895110e13d46db8997066646d452c8dcd0f9e379c0ac816d02ca37fc393826520fe1d3c6984dff8dfe51741bf818b26460c6468f4de7932e14fc6db834d14b1377637f864507d6118c81290670402098c03680bd246e35448378453249e4c8c18e8f648f9f13d46e686ff0a7e32f4623820f1b8e2bd4315932307d6118c3e7818a9b9b0d3429c4dc78a7e1cb43af883b0db20d346ed4a59912a311c533872d0ebe20ec36c86cf8d9e18fc4ce49979b6e22544cb8dc6917717a431f88ba932f14fc28d8f3f101611d465e872d0ebe20ec34486d50db2177431f93f71b9a265c51fc99d0d9f1b3c52d4a2394463a3c52c49978c6618fc2f4853f0dfe376c4cb820f261228fc4dbc629146223b47b794b11452104e2098a38932f1bfca0189970c623dbc0a18463133226e41428af70de21c4434149978aee14fc45d89b7132e20e41fb48bbaa1622ec4d184131389376e31f89d3959e274c7478a429b8f36dc6e34dcd8a7e21926e3c53f112a46146e0c53f188e20ec6dfca6713924c2451d4db78a7e22543ec918b0a7e22543af4d5b841218dc12e94d52721355683780b928c921ce0f893fc8cc3020404d44cf86d6414c43944a787be11ba1fbc6eb0c96500c79083b5232e07340fb80090d6625141fb90f508b20f7c05f80870112198431792e68013465c79081f7039a0ed4375864b2806129c267951b020a049448d800908b135461f59237017a3b9c2294d4b8a6e02648eb4d498dea552a620cde71bba167c6db4c19983231142518c40854300ac01482a09a130a3448d4d03aa424ce2654c0db274932662c68d548f871f0c4218f068f8311d49fb42a1901e1f049fb869b0541000e3c58002801300246a84c9180124552644c00920853216004912e990300249c34c358012445a40cc0091031129e00484a6985f0024a384c0d80123fea602c00922892fbe0048fc4851300241444bed801252ca595c00929cd2c7600494fe960300249fa4af780125092577c00929dd2bae0049422939b0024a2049c38012519a4c5c00928e9144e0048512930f00247e34609801218224c1c00926d926060048fce92fb0024994497b80123cda4bac009206525ae0048b2a92cb00247a04963801248a24aec0092435255e0048f98929f00244e14945801241da4a0c00920f124c60049072925f002483d492b801241d2494c0091f7d248e0048fe2923b002476b48478012211a48dc0091fe1212600488489223002476a490d80123daa483c0091ec10096004802480eb002403a49039872086c6eb48fd8c86509a47dc6fb29ad23ce1a482b890d715b4364827110d523ae35b86ad0d661a94a8447d380120f743e948e78842) (q (ReplayFast.packedGroup 6 0x35ac6528d79185234a467287c503d600ec3bc8aa70f12365c9478c9885b72d4c595819107ba13cc09292e502b20b6a5a9cb2b032205947af4b2b832206d632a81b488530facaba441587f62caa0c8c655032210a420a8b532486062c1bf8dcf0e2f379c04b8c10885310a40928717032244b49718f5e8e2f10a40929272885344b438b842903222e746d64717882a064432a90c327c21c5a214d12d0caa06446118ca9082a4b8c9f0805b025604c431795191de605546698fd1017212bc25a8449118a2c0421483511eae32ba779c62f226132a686193e09847105438bc1911ebd10568f681911fe10b6e7e8844319a5064632a8751258a0b6c35b85750d56195477e86a30d6206449568d3f0ea21cec4bb841502aa4c6a20ad2ad1a7e062c1bf86550e2e0f7423784f3082a049409588488e2f15d461142db9e2e44b432a8751258a4ab432a87510dca1bec77e873b0e723fac3a98ca9069a1c5ca2c81710cc20b6c4ac86fb1e8e0fac79742db8dca1bec0928fa905b5025e6448a88800302d4000402f812e00ba61fd09b1de530c628e8c3e8a47148c61840a58c8e0292150c6cb05410ffe30b83fe972707745c948d78692235a65cccb91fd904060898100957b1b9c55e4c858c524672580c3ed29c924ce3228932913b1a8464243f387e622724e6c34913992bae00f8aea81e300a407849c38dfa2c024e0c6fd138526ae4e089b30a4226aa7f8c25d1ad5379e3518de69fdb18142fe84549fd71c4c3a94c5182aa31424e0c51d0a5627025b7c0b516dd3e5e45b8ae49a8f18340cc891a9917345c6a3817b19153cee9548be51e7538367068d7692733ed47cb893885cf48f486b82e69fcb35a405b8da09fc74d7c1b14fdb828215627ecc1f918370a040d94c179836305c0be8c269fa334a4672817d1b613f3e614840d1b2d3f1e9388a8e9f8b030469f4fbf99ca36c40c08c689f6f36fc0444fa3816602d47174ca788ea092a64bcca7192d3e861ec8f9b97ca4aa42294f998a5a147c4e04f8986fa25aa7bfc20d042d3db6285938c997f4dac2434cad83260742653ccbf195a0a4c6534f6b8d461ae435b892e9ed30b147254df583c237d26a2c9210a3e255235ac6b51a893c867908d6a8e9711243a54f61824a334a7aece351966124c7144f5384860222006c5ad001a11527a1c6550ea522ee29088ba850f3b6c419407f80fe026a10bc35b042e0a1caae400b8bf6002a71ec5030a7106562da9355032a3d526e7c5f50c0a10a26ddc5f50c0a10c2140c2bb05020ada424c6b90d6e21226dcc97d0575042e06b810a997f325c14d82951b7132e69258426995f25f415e4ae98ada15bc5744c9d831e06c2157d2b1055e051a64dc91b08a5325e6dd8e03052e32ba55ec355157920de41b865c8e8b1d1464b8c9b05263272655ccab197232fc14b8dce995732e414a8293195537269268afa9973372465c829b1c793d063169238991f3d046478115193533461db9574984719542bb85d11e85307601e803b19a12eb660e80b70166308a5c2c01d27a52c3e5878bad043e2e127a8c3eb08a53d2e10b801f028d212607488489e8f3b4405c477f8c9e115422883f3076d06460c881b10af61af2266c4cd0efe028a6a6c04503e601d23a2c745052a0a5c6a64d2f8176487a677c6ad25393256697817b19dd31366268c9481e700a40794f418232044c66a4f3787860e22594cb291bd93cc6157809a96530f2c5944c4d991e05ec6264f2f9ed24cc41ad4c1d983a02d46b14cd39a5231a40bd8ce498af315c66981811ad13146628846e9e4b33dc69b817b18f13c866c38f1f86ca35e24c1c6fb0c924cbc4c14f078bb22a7c03a401b803606b277ec34f0ea53bce43a91328203033c0804ef18af617d435c915f05793b8e05f8ea69dc3091c8f74edf848e0d6a76bc62b2aa53b5609284f09d9f128c49f4ebf825e4b32553c3c3154d1bc61e183710de13ade39d874c9d5b17d4302842c85b70b6c0834e9b85be041a706c3651b0937c67c280d505b50a9e06a82a70d7916462c883949bd337ac6f481ed03be37c26f4cdeb1bd2078c7064deb83c207bc0f58dea9be737cc0ef8e0e9a4f46e404d4ccfa3aa168a62ac1ef281d310e0f981d095ef0a1457b4c3f88ea196a4afc6e909a90b6e25982da92b330fc4af8958987f315466781811a4d240e4818c431892101c61f4c438812102c7514c2d98ea34c40bd8cf092073a6c621840d1d7d229662284091d3d00061e180008fa322946168902862b147418a40ed84120cdc83087d101d917962f2915c9d4f0f5c237433f867e0824311916b061d21ae09b8feb1e7244a477748618a7e20ec36d886b111d1a2e09680c90d15023e35c808e8d2f188c90943038dea11741f2865d10c23f2434b83029d2b046c08e8c9a9d1714e4243837b02d20ddc2164e2b803202a2713c58d1ee538467d4922a806b4c2489c828506b21b9c17382ef006a381e0918706909b035488c44cf866a133a0fbd1ef03ee21326ffcef306d1379e2fa871c9bbb16348ff42e5808601141724ddb84e21b6c8ae43158a8204dca318314986f01140fb807498631b1c7978cba832306440d84c2b84125452507c6c70d96283a5f5cc3717d6086410f8c3097d72fac61547c38f8622a26eac5470a8a15045614dc7853618426e0c5fb0be651826dfc2450872) (ReplayFast.packedGroup 6 0x20c1d881cca0b31b6c518504f940e0bcc51a4d978ade365a32ed1fb0cba02441f195408ec308343b0504984fa0af2823c6c314a5341604790ac893f128424f8d04a08751747738932959b1b1456642efa7460bba81fd4c926cd40d60f9939ca06739e467c84a11cfd40be3118708a043083c13150198832341a163c2f304e20b1a401c8031c85347e2989374899b00e42664a6994d254b266cccd91a3d40566b3855b1ad1403e014911d114d40260f081eb1bd9401e06a86992a113ab60c5837f1d593fee4b185169feb540c55b4ff1933647aa7b6c0e71ed93fb660d82a303653d2e35c8f8f057d022e0458f4a9a7727dc26e89fc970b21ec5c28db898fb34ec67d817b18f936766ce8da89fd7063c9ac4fd787ae43ca7cbc3d727510c868ee8321042a03a40124c4b9c6e312c10e8e7e9f13243497c4f6f81923d3a489c913126e244c29489209e6b18a43914e859d0a15847484eb184fa0aea489c52b0a5a244a755c1b506c138361e383bb1d55129e0658679094d36ae2fd86030d0136766d8855f1b4533660be8cd893ff137453d498793f213744ff474b9b3a35ea226c44d017a19c43a54393930e0aea039c395072601cc9444da58926332a66ac117023a33526c1cec71a2a128c7584be597ca51b47734a338c6250c234cc0d523e918d631a8698945b28cc26e8a2c987b031403f4a49822a33724efc9b109ba26e2456c647138521361eb83d106f91d860e5824c89ff17ec1264225844a1a8c2fa87250ec2062c1bf8ed7044a1a8c2fa872509fe2a2445647618e9e2dfa27fcc8904490e9e31b8f3509fd089661e89df044a0e9c61e86290e4640c442686f90d4a1a7c6ea85591b5615746d386630cf619d46b48daf1b1e38340f683cd0ec20c048de8ce1261202244ac8c65027202bc1528ca3091e14ba2aec55d149130f661a83a694bf13747eb483f9fda360a1d3c3a7107e277e2ac8751149d11b62368d82907f08941d389df0c6217ec2f986f920621d4435280d5155220fc87049df8ea21c8a41fc99b027e04ec07c8ceb02f10e9e112903101aa0e9c41f85591baa277a41fc3a70ab23754112903101aa36146d384dd13ee0cd4529450d987a367c55143a7844a40c406a883f074e297c5008aa3066a30f46c043a7907e089481886a521c218a459686f90a8a367c6d383a70a1a191423194651dae4c8c04c91db08a6177c1228d8a9b3f137455c483f844a2cb437c883f07de191423194651dae4c8c04c91db08a6177c1228ab39b1a362c2b08d88907f089481880d5107e151c55989df93be3612559c2250df22cb431490310d4a438406a883f0a1a191430789df1b0635ec7f68361046a10ec10694dd1f11277e1a0833713bd0e9e6c08da71b1614341b08645036a406410694dd1aca25ac1b2837d1ae610ec1d883a705621a0241fd0310d4a4384099862901aa2cb437c883f0a861b6426e8a5313ee43948c4483f8a8636046d3850d0c8a183c6c58361046a08346b281b10432353a112c225186a20fc3a78d87068a36a46cd84dd1565366e19b8a5495532aa46d64a4f949e36b2582c623160933961069592953b1d34669483f907e22b2524cda51b56157c6cf483f844a30d4524455d8aba20fa524ca49153911b67f88d8488d711b4235807494931d346c38aa908c611a421d893105aa36a46728d9b09460cdc52e852d149122de33188b69b3b35bc1b28d5e955336a42b08da2953b1d34527483f907e369a527cfeb1b6115762ad855d1b3908966ea82250ab236aa45bc66f067f03143304225867e293c6c3874f116e2a2429585210dfe0fac99194652b0a08140488a9d15523dbc4d586d90c46526ca648224949f0d1445bca4f116e1d3c531c5591b61293e3a6833f0f662a2219fc33f115922de45b8f9715a50cfe19f8a4f14c6147452a4ff18ab63602527c337149d3fb66c085611afd3e5e29e8f969fd7156c6d44a4f8e9a361a19fc8ad0a4214ac527852b0a422aa42958521153a150c80a888f1e1a404419f4d078cc6341a300c5f90c021a0a787c64508c63c3c8334f999f322a947e8c51f14f53e6628e8529150d2ee62fe85f5177219f22f2c53f0a3a11d42f24d19850a34641744f6f84aa26aa68cc131060246f4931890d115d341e337860e99d7031469349a59a0e34642cf8cea933f3e644cf852113493d861f083dd0d013d7e32284589ea714d46444f0fa62e114a1c0c54d07013bf63e5930a9de701040238450839b07340124edb923611526f3c2af19a52d4e27690068e1b14745a943819db60e0444785e710011a36386868d0e15365e37986d72176311a69ec4190d0534a631594a0995f0ebc4994ca985e61ca2653c565106132968b18f0f0bd5326644785ea992b15fc3cf423f847e0d82611cc23085d323e1f587c68323064463fc65518e7174c956903509e5308e1f693e6973b11f4a664b8f9b5a368c2ae8db083ab1d4484441b5846a08fc3074191832206d40ea4b2b8f8e14e20eac1d524a606420eac19102ca07522eccc7f1a0205ec69e42db992a31ca0eac19102b22cac0c8816d05b60f8492e865525c64f8409881250bb2368c22e81d48bb3195416d83e125c601bc2ec86e9024a4f84956929f171e3f84325862f173a110c26c86b31ea63dba5cec2db1ec24b8a1b8c37107760e825a9c137194d075664781d51b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c7c786b9049e15e415c85f50d461c7c64884271f0a432c1558b6c884f03c43038f8f049e15e42bb85750bea1a8c38f926d0a6a14dc648818b06fe52742bd8b6d0e7621c4308816f16ba0d7c2ac84270992432a308cb9702ae16845908cb916621ae415c8b670c222cbc5b58b57163e403c0588b728af303c42bd857903fe245c0b4815302523fdc07a8025125602f40318262922f093c30380f11f1e14dc7a5942116c2055c5ef460785522dfa127c24f01e2181c0b58f8f122e435c35c82bd0bfa17d459c49178aea15dc9368b7e8c0f05640b680f102d62e345dc891721ae07fc2fe86070bea19f49c48b1a922f2e347c785750aee4ec4936927f122d24be5b2871e8d63032c1ee897a83872ffc7cf40f181e2057c0e142b187c249720e1c1c31f3e03c40e1816917fd0aa675b8b6c838705ac078c0f1225a03c435c85750af6070c86681ad057e50dc7cf41c38386093e38c8b7e838703c435586b70d721ac435181c3049e32440a7816305523b5495f892e8553058c35c85750aee17440d882bf161906c635c85750af62e9c0d841c381e20ac42fa85fd1ec20aa41278f9f0262070c27842b18ea60aa61278f9f0552093c6488f6b0d722e2a154c24f01e215d42bb83e105623e7a127c0f1049e03c41548aab02b2371a555c0f10bfa17d409887531ec213ca154c16d1766093e866941081e31ae42ba857b055203c40b1824f057606c4598893d161e2c4c1b28611831615d45de8b35178218445c3493d8aea15dc97a85850bad093e35c8bdb0f523dac15f40f185523e7c07882a917b6093c21d86b91ed60afc29b8301237a498c2378443127a055c5b0493d83160dfc30385750aee15ec5f38ef527462aaa127c2a90d7203c45858bdb1ed60afc29b85f50bfa1a047b586ab0c0e1ae42bb857b060246f498d875124ae168404d824f0032381c17740f185523e7c07882a9127a055c7b58b60927b03c41548b0b02de1aac2fe85f51d6e1d343a9868108462c52078cb0b05521ae44fa8bf9127a3ab45a182bb24aa2ea40784b4385522f6a58ad4bb0a712c2e2fe85f5168617d42fe85750aee17443418f1d00d601bc0c48b7e8553494c86c8b5b08762fc40b68165161649fc0ac8719031600b42ba8eb71a8a14e41fe82a91b8e3dcc6f48b450ed21ddc58a42a985524c6a6e3c6b91b8d2d6e38c85fd0bea1a043a94b15962a4b1c5ad50d9a4a61c644fa90d79a8a2caa6e3c2bd0c0e1ae475b92329a8b1aac75b94bb0e992d0e33f8b4297ff49945b04b4383160dfc5a1926129f92f6e35c85750af63eec5dfc2bf24b52ee60ff86ab0d6e1ae435886a3236e2ad44974b398cfa2ce2078c6b9057a2fd40784ba79ed60aea5c5c2bf1715245e0c5837f1686245a58dd3c904ca01b45dc491783162ffc58d8ba7000124566a285210a5a245a489cb3b008e010c48a891309a52e965e98bbf06ca2ec25c8c18b0d7215d42bd935902b60e6c5c88dc716812cfe59f818a972f2e940f781e3172d2e965e081e117492e565ed8b1b043e2e52862c0c31e612e2e2d38bda96eb2f4c5d8821917212c3658785a71625231e10c821d161903c65ba8b2f16ae431446380f096cb07fc33d939c96272c4c10d8b8a955743149f78b7115552c2e5b280b316152cfe2468493167d3ab671e81571d592cae0c5837f0c0a17d459550d5899204327b5c18b06fe17d42bd81fb22bd24f65b980b716c924560c58575122a24941c1893c97e32fc40c545a7868a169a5efc5a117bd2e9e5ca81dd174d2ea65d491e103ca2e1a5b3cb6716e92fe60c583c3078a2fe25f3c2d317bd2e3635586b1008a2f9c5c68f6aa18b062c1bf925096571c645954b6196c22dac10f8b0a96cf04745b34ba9a3c22ea2681c6531a05430602f805908dd41de0589076a17b13a411250bb8c524852855c59f127d3b562fe85f51da9429e02f805d21b1428e9028fa4a1431804a9650058892191422193170d05132e26584c30e613fce8028ff29a7b18ac69e860e8b0f189c315858724921a1284dc5fb0326074276ac4b91da940262eb86809be740246f944d58896135284bc6e90ab13fce7f985589dab3d8476a42ef85de0ba27b4c6ff204219c43074dfb9bf63da468050959cfa39e42b08e729f4b1a1487f868297e30eec1e28bf09d0b207c7d24cd59d0a3a32524ccd5149235ca82ed45d07d63b9c7874ea58dda0baa5e1c2450f612ce6a7e8bc31671172e7528e2483a3172c0e84ebb8bf641726dec6451b321a0a658ccb11c0a0a5c6de45cb8b9607626fac1ef1be93a762d593109cd30f341e28e689d33360484b8d84863f1bfc18f4e9784ba050a074c28d01d112ee84a89f6896312ec2584e958abe359272ace551d323aec1e38e969cab0f2474e4cab9d2a426a401ccab1006157c6608e549f7327dc50d89e3140e21bc7dc89daa13735cc08c8ca09d3b0f0c1e58e9c9d330f141e68e9887ef15dc1fb50978abe35fa660ccc1052e374284ac2f314553956aa88e3e9ca3396472a855f1ca1423e1798a30a10f0c0471f4eff8d923bfa172c05d00b60c241724b4d8a7a11745a6507b88ba20de41b85689cdf39bc75e50799dfa54ca83bc3bd1f7941d602080471ebd0e9e23d83a69a9333a433e463d8ade18f46a4507380460eda82cc6d920b1418e36e8afc8d8b1b144fe41cd8dc22eba041c6eb282e) (ReplayFast.packedGroup 6 0x3da218fc001063d12c600084b0954f00047f64a9180024aea546c0011d551136000844c854f00041534a7d8002401a53bc0012ac929a60008ce494670004787433f80020cfa4fac0011a0d1a660008698916f000445b41b5800206d24f9c00119d527c600092bc93c300047db49838002260a4e6c0011be127160008d2692f700047974977800236fa4a5c0011c2124f60008af48cc3000433042238002088a22bc00108ad1ec600087b0918b0004462492f800256122c5c0010b1523ee00088fa925700044a5492780024c5a48bc00128b1244e0008c0c91bb000460248c78002523a438c00115d52186000932e90930004a3f484780023d9a404c001264511de00084768e6300043984081800202023bec0012525039600080e48ec3000495042a380020a8a166c00105990a9600082a48ccf000433344c58002131238dc0011f511c6600091988e2f000489f46d380021b4a35ec0011e51022600080888d73000442340db8002036a35bc0011f011aae0008f64896f000425b460f8002183a351c0010d79193600092268c0b000432285fb0c1a1812308c5fb0c0619f2303c64f1db50fe60388394803b007401183f91221181680284528bfb460c5358a7a8b5f16bc69045798e5a46142bc45f582520ab47fb45d598c2369a2e8c26f2a2515ee66c8d8e8af31b644dc457785860d8a2bad08f13f9074662181d08a93147c5a643a78a920e9a298c63f20f113ce534845088cb3fec80944158d761052078c51d01e108ce119909a886315148a04427866e356a207c64d0ec10fc61e28e0c873714c45194303882e3e5a155c3bd07e10aa606a89cc849f1bd443041e98c2e0c0a0e1c0dd1d1506c60148aa6831711946a8416d8dfe1c6a078c6c7081d025e36389c48003000402f805b09e6000421380f103160dfc30285f50d460aac04b8725219205740a68431167e40e448f851f124d025e00082ab01e2109c0c5837f122603ec6dd814b2071000621380f103160dfc30285f5000205b48648431012d05b6213816d025e49cc0788c890002062c1bf8dcf151105b6000842701e2062c1bf86050bea32240d8816d000203c4644818b06fe3b5c544416d800207a459f80f1084e062c1bf86050bea49840b681c3219210c47f841c38ea6070a0b6c1e902da301c000856117f9070e0f4816d00022cfc0e141e981e23224000842703160dfc2ea416d81e23224000842703160dfc30285f502da06c686484311f3105b60008b3f01e23224213818b06fe1ae42ba857b1512373c6dd8fbb273605841cd8b3113f214844f84001800205b4213812f0bfa17d4279888b1ec105b69ea80f1181e109c097818b06fe13cc1ee8dcf17f60aa422e81428003109c078818b06fe00046dd815b0c210006213800102ba056c46e80f10c0e49945d2400181e20004607818b18060f145a0824f092229ec0d88b1908122fec0b6867b176207a4059852f16a206bc21341b181e2300c607842702c215e40d88b74835f04848f5400181e2300c213818b0aea15dc2e88655000205740a4815b16be2c6403c81af17f6102405a92cb0efa202435541af81e22d8c9cd8ba4800316dc0788c03031615d42fa85771682124408d86b7163205b44fa926d17f62ec4204800114ee06bc0f291bb2a9e29f235bc42702c205b42bb857524da03c45d292231e9e109a355c18b078a1182308c0f103160dfc76b824e8af3109c078816117222f4a213c18b06fe15d42bb857b084e01740228047214e2dc45be938312b5134e24e8a94884f03c40c5837f0aea17d42bd842709a615e46e783dd24ba43342798b2f2572457c098849316fa3bc457f8bf513e5181e07891e8884f03c40c5837f0bea1a8c2bc8dbb09a6109c295851d167e40a481c8ae102ce1c92213c18b06fe03c42bc84271dae49822bcc4d3012f025c7a98f98812f03c404b44d381e22dda213cb7d01e2062c1bf85750aee174476b80f1084e27d438b442781e2491a155cb3b214e011c022804301e215dc6078ba317e6134c85542a98aee15d47e38a8d28d22a42127c5770aea1744078818b1806303c5a0849124c1070e9308c1282db3044078c16d109603c20b6c0f100b6017c27980f100ba15ec2ba816d035a016c02c805f03861c6429b8f3116c105b6078805b00be13cc07881c3055205b20e1c0f11676429c0238045008615dc6058b5528163b3c5fb416da14e011c02280430d561adc2bb8977152a2d2c5b8893e81e303c40b6816902d6057c213416d81e2057c078816d02d6070a0b6c16901e303c40b68163055505b6078816d02c6093c0d88b0f118e2c4a127c93d01e105b60b280f1849e05b407884279f1e2d82078c60501e21adca66824f16fe15e4595416d849e15d42bd935902da109c59880f10d72324430382bf03160dfc5b593ef066e2782213c6b90d461adc07886ab02ae44f40b6824f0c22108c21385388c2303c4127816d0aea15ec9ac86b9057e3fdc0988b788c0f4ec45b18b78849f181c12781b117c6181e30280f10d6e53341278b7f0e321d4c6948538849f15d42bd8fbb049e3e7c35c8bbe849f2dfc4fa80f10c0a1adca668b2a81e303c4127860702ca058c2bc8f8f1729181e078824f16fe15e633d81bd0a6e4102213c5f50d4624ba127c24f02c6057c07882ab829e031c94081891092018c9e8424f81e2)) (q (ReplayFast.packedGroup 6 0x1c444f6909314312dc61fa86bf10fa202c3938f170a2e27f45b88b7313da424c50c86cd141a3b644fb4b73a8ca1d425b8c72711b605540a590bc96bf20ec8c28c4713b6263c0e78a1096ab34cc0be8cf28b8b04dc46185c518552ca605d80c708d21914035806d1f4a0ed44744aff8a8a406a4e6d2f523d6222c804408184fe0d2c88040638102018a4dbce9701451f3e0b981770f8b03040c4478f8df218a4489471ba23e469c372871a897f2d5425f913287ef3a3c1fb478981be447a153c58d04ce0a9a0aecc6902ba31e402c8f4e8ef741fc05144d38caa55aa24dcccf01dd0576022804318a62d7c269877b02ba126c627415d98d2016c0ae8c7b06ca222c051477b802a0174147877b035631b23c0c365014500de02c805f08de00da3bdc043052e0a4c6278c7b02ba054466944d38086314c0238c830946134c643449b89360402273c1e1058a3232156c2ad2479028e2738d6b0ef6028c6168051817601423bdcd6b0146139c6168cf11a62389498f8e0f02fa38dc659877b1866058422580b91c3638b412387cf1bda1e14162878f26824afc718477b996635ac0518cf109ce34c40be8e37185a02ec3c081651a7e38d471887eb0f16110c3bd92c91c5d1e066598d6b0146139c6168cf1263e383c70d87cf0f0a1e2c3c787811ad6028c67884e71a6205f471b8c2d257e38c49a08b708f0335ac05184e7185a33c46988e25263e383c0be8e3705860b146f68247088647bc7178fa31b862dcc17644e79ad62df46b580a319e2139c71b818118ea02ec5ba8cb30f02123c69f8e308f0335ac0518cf109ce38dc0c08c7516ea32cc0678e25263e383c91a82471bda0b1408a80ef0f0a1e3c2a2810089cf26dc71a8d6b09ce38bc3c08c75257e15847184781936e38d46b580a319e20524659814b1866139c71781130f022de4247912d1c61139e6b58149196626dc71a87810f1238b40518cf123da38c41df84a3091e139a3c0c7811ad51e266b589b70f0235ac5bb8e351ad6112c63a814919661f142478e31096a1e223e2cd6b014633c40898b79087638ba3c4cd6b1d7e3d723c1c12b05aa09a406b8f851eee12cc34c45ab87aa3a742d590728f03028c67880d3019e2dfc698429b973e1fe2051c9cd1966048469782b518ea389490f92f523d603048db8e2f1866383c08c80a31a62053c7ea8e3505be37cc5c392ad1c61028e0908d2f1c4a487c03691eb1c5e27346598bb525ea46dc707811918ea03046198077015600a4068817f1c6e4a1c3c080a3044e0a6c3bc92f70f8a4b2c71a83fd1c52059470d87d124f21bbc2c887871c722bfc594429b939a32cc71292f5236e383c08c921f024247ac71780ab1a5e0ad4014878918aa0a6c9478ba127f238e470d8dc3051e05947ae858d25151e064e68cb31c4a4bd48db8e0f0232487c0608c33024247ac7178d2f18ea1e0c3c087890eee0a6c97b8e1b02ca38d24e6cb831c1e2ed406b81211c4a48ac1348f7702b627340af82df186638c471a8ded1be6047401e8b8a970f02b40138b869717009c090921f23d602ac05d8e2f18ea2e1e82d92f69707035c97f8e24914f0f7c61b429ba7f2229c14d8e0f24f6370a5bfc14919652df60a78e3496f33dc497b4b77829630ca5bac17d029234c25b9c3bd16e3112c7164b6d8406241a5b5c5611d912d9e0568c6496cb18a446348258c963f843078fd3195918fe31f8a7f0bda1b642a18a990e5a0ce44479011236a29ea31fc5470c7e2d944478a291e1a2094495916313d9209619b8a870a8e18fc4478f0d10492d96a24883a8c7f1d7c7f4883b0c7e2a4c5148e8f13452d3606a8b4d12ad2d8e314874929e92d866928d8d064a0aba061c0c324212d7e63782c518a52d6e32793b9221e55ba5aac71b1e012a16330816e94f3190c918486b88b23b8c22742bd9e1a34420b5c16b05790c4679c8137062221aa525c5c320aa48f497e49ff94f629fc4ff8535150e17b454d853d0a364644907943d149a20d409985f1149610c45144a75869a1d447a24083a82e011c041432d9fc60cb22f6ca7f0a8629d432a85ed069a1c9c3a889ff09d23b242ac95390a6a17ec3914a758bda29fc36c814314ea0d3431487250d4a1a9ca638a7b150e147488645ed949a2d542f64a758a3627fc88545ed8bda29fc53a8a790db22a1431491bb0a362d5e26e910a950b55ec5424a798bda14d48dd8629028529d62f68a750a6a46ec3148a7894eb17b41a780d514fe1c9c818851b14ea11ec9034b55949a29fc36c8fb5112e1d945a54b51869e52f22f6c9ed14fe0cd42f68a7a969b04cc6184b31821e0384598433d8a8e0cf427681b710fa223c7884b4b866e4f7a5a2c2651c312d0e31b820917064f7a5a0cc091dd64f7a18ac20904e60cec18a48578c82170caa4461f8c3e06843eb85b70f6a3c9c42b4b3f868a43ac12e8ffe883f476c2ef4417883e105c3074b3ba08e29348488a5a967342e466b48b1a15e22c259ac0d526dd2cc6134922105752cbe9e8935927660ae2595c5d70cf909ee48d827b00492c869c9815922b52c7e1a4887a96371534903813707ca1a4c8744b1984aa26fa4dec25d13790a6636686eb05312c568108666800300045e14b1380024012265c00109952c3e0008d3c961b000482e4b0b80023fca57fc0011d092bd6000943a95d7000480c4aab8002) (q (ReplayFast.packedGroup 6 0x13c424a850315651f6607e87010ea63bcc39d804700822b24a96860d0e02245402d80590312004c00880410086363424a814702b248248b8805d00b60c1c020804311de170e3889434845f23c447188e521ee238207ec0fd1de61d4402380410e761cdc0a1822f08ba3d4448f422f80b601640c48d8881fb2614779853b008e01143a489890de61f644b7844f0b6619042e188ef01fa258436d883b128e224440789351db211cc2f68baf263a08ba3ecc749131218ec36b804700822b24a96891f07ea254c7e089348d670974469466b89ba251a22ccfe10ab1113e02380450c824d12207c041008612546698eb712b10d761fa8511029e52da0e5c40f03962b4c2278a8115461474561835d1a3d113e2948aa2881f072c5698ec50a6a14dc5618aa321f229fa1aec1cb15a6427ca8641cb8e021d3476440098012546c09294568013465c97184810d663f84374864b28060fdc034812f0012113c22885f91236072c044400989021acc35291971fc21ba432594030012116491786750cd619e439f87d91ebe246c20788250e3e1c746e6835d1b25209654485391b591f663b082430465116635986a5232e3f8432593e313360fac31784590c1e090c41247bd84ca393c05147b995322b3c84e8ae08ebb170c723471185e6024a384c6f507ca081c7d541958dc6065235cc0c50135197619b806780ce294a30cd0151ac91816773886a8ba31cfc34f90888a4f03544be86a28a4701040238ef315b64302285d1cd25b510a6773841d085105ae0b582b889f31b2ca0a44e19b4e3fc475c44df8e763af217ac547152d0716294910c814f06e4351409d8c2e029a049c09d013e278c0f48a1905ea28344fb822f1436024c29a8537140e27b409b8523210634ea049c22f143607a450c809d012627dc04f89e30e460ccc10484df140e04dc23a8eef038a1f647e6851d09f1137e04e822f16b6286a117c1e91432137c2a68a070a6a08ba26fc1e91432027417a809f13c6137c4488897101e1d9427089ed083e2d2c0a144e183d228644fb82f5141a18cc76c8a07297e27f226fc1e91432027404989f705ea28346238c091422050c320841f13da52bc29483830c66281c29a8ea2883f1be429b8ed71012118c3dd91db0c09100e2a38db085eb07a450c809d2186027c4f185350a6e27dc503935113d908be2a7870883d3027c4f1833903d204cc1d58a1b045e1f2c44482f48757151c78541e9813e278c19c81e9143613b443e82f5a36a27da0f4c09f13c60ce40f48a07013a5364285422f813e278c04e93f1226e263c43a89da83d3027c4f183390cba286c09b81c5062221f48cd8fcb1e91071604e854b210627f204fc09d0126236c04f898f0eba286c81587ff102e1ae44248333069a1b945038a1913fa0fac45d89ec813f027c0e28a191f1a286a0e2c1c51435027e04e809311b6027c617834d28e6281c7a2871f13ee27b47cc8a0d0d3e187420181430a82029e31c825920f5027e50c809f014e02746c9873d28f2155c50389fd216a27da04fc227013a027c0a182592392028a04fca19014e089c37f809d0126190c43b8af52106276c3d4809d11b227f489591a701fe0eac67b8d0118a6137427084df05ea1cf404f80f3192651e40af8a070a423452053c09d14b2342c4ed8143240627f42a280ff1b62469c68b409d8e22278c0538a07013a050c0f489ed045e286c3a48a190a4e0d1445d89fd20024a644c7422f83d227b4053882b140d07a6117841f14361c444f1834d03d1107e117809d02861c444f180a7140e1d243218a190a42024c46d9001131e083c1ab808f10b20cc2117c09d02861c444f180a7140e024c46d822f14361d243218a190a424004682898e845f02740a181e9111a029c50389f708ea14fc38889e30dfe024c5af888f112a196c7e48763026613dc2b483e308b614dc4048fef165a3b5c6a5841e83d31c9c3a6409d8caa1d444bf871113c6024c46d809d10920d5c856923b1a1102764c78257014e281c10386390a8207a44f6888d0caa02743dc87bd20221d8c2e88a1904ca483c69d85570a6e38ca04ec98f04ae029c50382070c7215040f489ed111a18641178837013a193c1f5845b08aa155c39d84e91a7656024bfc6550e22278c1a68752911b029c795471193ee1c440538f22905718cc4fb47118e2228640538a071056286c3a4814310bf0cdc9f487df27bd20ae0538a07026e30c44fb47118672029c50385098a4204dc2a083139e920c4443e888c814f142405385550e99029e284874d0a12029c4f689f714321c444fe86e5218e21f479c809311b652e478a88dd026605044c7831313c51c4686388870ec614b48d240a78a12236c053871113c5029e8898141014e3adc9a547118a66142450c874d06724c14285c9fd0a8a440c4fb45098a121d2450d882b13da236c61789e30a6a024c19b84ed0fbe40ec4c78a6915de144c285871128d61c92415c53513ee14a488687099e2e27f2284c1430a6a1d4428489ed260a27f427485450aaa543468f8d3b213d142630b845d11b630bc4f18535012620ac392833312fe4f7c4c787e11e1a194404988db2222418409989db13863b4428490e08cbb188c1a2865d068a21f4774854d1ce22d7c4f1465d84de1c22213c6370c320974104819d066e109c42f865c8e231afc43e8b710a66) (ReplayFast.packedGroup 6 0x51c07d80130a6e14d400a88f50c6623e200ac0fb01fa004c29b90c10c52005c02f838d0022016400a805d069a010ca7a827f166a3d8c8af4043828e03ec0098537002214d401b809f063a254a01bc8e311c218cc4724013802223bc021814700221c9c009830b06bd004e07d801300b609ac07c8037008e057447b40478026016c07d826b01f200dc02388c102bb0d343e740478022017402d80fb04d60bfc00980f9002e017c179804707320e4465b4047808600440a3872706bd010e01b80fb0022017402d826b05fe004c07c8efb0086011c46088f724fa0bcc65a4047808601160a390610f96225c2a38400808703ec13582e4808318c42134011806e016c07e91eb0082010c4ac80fd008e051c22d853b188e22543b180110a3615a2008c147008e03ec01b805b01fa47ac00887270ab2232c009826b01f205c44688ac903a900460a3863b0df203f402d8059008a004c00880430a6a09ac07c817302e20ccc468842508364d2c883853b08822b2435d86ad188e2714175888f040a0bc478689510d66272c0ba404780b603f48f5804701f600dc020804312b205741368535045e03f402d80130022010402180f9125a31340b8849325f6317a136c1470a8e03f422d894d05f21d8c496851d0ad105760a3826b263a14d449689190c662532023c047008a192c9a240fb806e051c39380410086212c54e4037806e146c0ae826d04d603ea0bac175118a097447f426b84d603f2136c15d006e09b44608141119e1474464426d82ba00dc143826d05062c0c47a4283806e146c0a3872715920a0a136c287006e146c1cc906900b603f48f5834d0026017418480f90e8903ee07d826c850f00dc14380fb828203ea143c15d006e09b6558890882eb097412a88b482bb051c01b851b0e4e05d40ae826d05071d4431880fd00b2005c02f90c321160e44628426d95920576099814722221f2c44b8175006e146c07e90c10c8a18a47f4815d0e3a1a7c45c415d828e3fa407e815d12dd09ae86d931d237619bc8604175828e04cc1d58984806f016c02c818902ea051c3938047006e140c0a08d8d06be0d84769822f8a76051c07e845b0ad220c42a88ee90fb100de0ba805b00b2017402f82af045e017402c804300b6010402f8b610dfe051c39380fd088210dc6d6860f13ea00dc318874e845f051c39380fd008a116429d845b05060bd441c863b0ad22b244a688cd123105d609980410086212c63181750086051c07e845b008e09ac268822f0db2153c502872c84d7051c2a384db028e03f422d856310623cfc4a9422f828e03f422d893b0a9a3cfc7ee417581fa14cc28390752181057602380450cea16ca0a3c98902ea0574117805b00b2011c00980110082010c29188990e76051c0c48494845f016c02c81890e92011c0098011008222640a3840e82eb1bec0ae80fd002a017431e828704fe0d24117870104da19bc3318675166a457c1a4805b00b2062407e801700be4bbc1c684171e3650ac0ba80fb064a3632117c287045e03f402d805900ba017c0c4838f08de148c135931d0e7641fc6af438f8e922612143c26d0e92261431e805d00b609b417f8749045e01640238041050e226448a8189071e400444f438f8082010c2e1428781fa118c136c5230aae1cec02d80590312017c27889350cd6362a117c357089d05764c4822f01fa011c020908311320574231826d0a722a5431494f520d2251c02f8a9f00ba175c00b838f0a8a0a1c4a68919125a297c4ad4287808e01147008dfd0e3e31042bf89ea84db03f40ae8463008e010444c822f0c4e20ac29c415d808e010444c9083045e2a7c07e805b00b2017402f846f23a2148c1fe8537083a14ec54a8f0704da0a1c0ae8966850f2a5407e805900be11bc1fe8047008a09b4700913502bb1854020815d008e01140218287127e249449d89a502f62192143c04102ba03f422d80470086306401380ad25e61de41f8894d125a0a1c79643f1808e01140218dfd134a380438f83f10b764cfa136ca95008e01144b88949126e1374700422f81fa0164023804100be08bc84188990d4211bc136894909d203ec412426d80b60164020804300ba017ca39826c8d43011c02088992106193c1178a9f0df603f422d805b00b2004c02e805f08c61a8486d90c30c523cd419f80f9139a0d3415781708d4324844a48955122a427429e876684db06246f3422f81fa20dc11789250a5609b2117c70100b61a8407d822e906f1c0424e8041008e2a54412889901f5209602380431b05139e08a84e684db03f402d822fa3d636b207ec0fd045e209402c805d04da1142412c059008e0114020805d04da028c12a8d0311691c7e023804500863ad470084a3134918f637383551049114612e80a2889f2fa46e0884885cb0b944774305840e18f2117c22f0082011c29d8450845f08bc07e805b008e0104021805f1de6191447489890aae222c27890bf128d08be07e8ac90082011ca9683f5045e261449a89532236247a117c041008e54b41fa84f31592191445f872700b6011402e805f29ea20ac2eb844f1fc216d482c8305045e1a7c38e871f069a05946bc82f31f7120aea7a8015002e430c366853727551f66623872d0db224fa07ec0fd0e021f643a64825850a336a3eccef30fb2016c02c81890aa6010439d804300be)))) (q (q (ReplayFast.packedGroup 6 0xd3404790ac805f097432a8265136218e410384e1005e109c1a683010976380c1a0809e89c3184c2b686f507ca4e04a944427a63a29ea1d3c3eb1189082e55286f5084e0f94105834b0a9a0f9412e86370c2615b437a83a71362081c77b9184874f09fc1f286130afa083c984832f26ee04cc49c83a70b6e497c8cb8aa08417097431b89f7252e0d04515820b040e514c4d842ff9dfa458a13dc2f90a3a43420f4c27b0dc23d0c0f482ff0dc109ee380827b0a8a296a13dc6e103d20bfc1fe827b0dc21d24380845d09d2296c27084dd14a51c0637081e905fe52fc53087010a3e11742b488331f9212b452947018a82298213dc6e103d209ec17fc1430e9229ba13dc55514c2155c2a48a5a83d31d0c3e6847d0dc21d743c78ed1144a1b9438094b90a5a194437d8f1510ba22243b28f3303d20bfc1fd813b0e8a19bc011827a8f9b29842a0911b14a51e3e2ab87438e86296a3aec7010ea61b823a2c47d07f600423a1c52d208e424c4438763234a294a390c54510fd1b863ae874510ea289453786e10f1e43c43a18a670d3e15bc3db8a610dea0f9423d87cd2186436c3908a6501260ccc77f47cd8a9611ec24e851b09ee019c45847b78a6a2d6a3c7c55514c2427441385f1208a294a3aec7450e021d7443a8a25093a15549dc85a515fd1d76530874514de152c24e83fd16751d168418a5a8a17473428586d31f251a36290868c8cd719543354739ab1a14aca00471f86c2364a38ec2d10bb913ee8bc84fb07ca29ea38ccc57278e0d9466b47138ece13ea367caa509d22afc26e8e6e859711742a085690596230a35bc51d1fa11ace2a0809c8d63119c02346a187e60092347c9e51ede556a06dc2850e320bac0c680da8d1709f406a82d513e20b6415d467d840600ca261c559099254b2227cd731ae2157c6bb442f8dda1a62174c4dd157d0b9e1d88172805f00bc16dc65510ea19aa017ca7b0dce14dc98e8655005e0d6416d92f50f5255ac173825d0f5244b47108e1f0ac238748f58127258a32c469d42db86b20b6c12e8d5e85b70d6432a8c7315660a7c9ce8d91238607e47d6925e805f10bc29b865504ba09940178d5f0e763d6430c854109d254f4552402f84ca1b9c29b931d0c621be43d4802f06661c4c0a6816105d21adc9c7873715ea0b6c4a58121098622f48f5844e85d31cec1b5934b0fbe2a942a0831114a500be3738537263a18c437c90fb165a1a9c017867d05d21ce410b83eb0c1d19f67c281210f9e06240a591eb00da308a217c537263a1954318834d28a60d54293935304ba09943068d5f0f52052c55e81af085d19ae12e85b4884f29ec32a87270ea218c4a398a530a6e109a325c75101450af65a58b3f0fc21a3c15e463d817e278230ac3490755182628d8de31511181e3a488748c071d2484145c399f6215468745bb85f217ac7e6888f1e1a481c34d9146836f0da40db87e08b6b09940514009876a0022059cd690166309a2d9c6030bf602fc04443f1824a0fc2298c273066a14c2293c34d135d004600885268aff00445a6454f80221e3a13dc01104f50076008801c872700441c945238022181a289c0110d6113c6008868a892b004464d432180220c82232c01108c911be0088b8488d7004445642258022089220ac0110829113e0088fc2888f00446a34441802236e220dc0110d9d05b6008816c881f00443db440180221f32047c011011d0fc600887d2800b0044002429f80220a7a1f6c01117750eae0088c34871f004440c430d802230ba184c01112250bfe00888dc85cb0044a8b42af80222fba144c01105110aa600893ac850f00445f6428380222c72136c011138509ae0088af684670044154422f802227020fbc01113150746008851282eb00444ba4173802225aa0b8c01112c9057600888de828f00444ae40fd8022255a07dc011129d03e6008894481cb00444a040db802224a203ac0111245017e008891c80bb0044488405b80223dd2012c0110049011e0088074808b004431586fb01aa0114023873b0e661cc44b1805d22de45c40728463090e016c1bb903680bb00441a488de808f18ac32186fb14f2011c8bb805d27820224837405d808e45dc02e805f20de02e4821405f808e45dc32187470e6229e437d936b1012004413f80d5042a084c18c802501b60aea02ec011008e09fc06a86fb12822022023c0450e6a45c402286e509d2118c39a862b008e016e0088213042a51f48b7834902a604e45c2815710da009400581fb071606b2023c60d085e15740a5916e808b0d24008827f215a419c0228def0c861b9406a89570df64f4490186ab22f6011c9d985b503ee513202cc0110406449c5dd8178808b004413f90ad0c8645ec315804523ba0cbc0e893d1165e18349d9875d057207e4131846b246e4b7c33e40458022011413f80d50c56190c37d83250c12183c1f680470dc63d540728486808f1bec321862b064a183c1f6886104fe42b48bd80110c564f449d982bb057203640fc802504c611ac0d3806d16550116321917b1ff218ac37d83eb146624bc1a486fb1012084c119902507aa419c31580450dc61cf4586844702ae271a022c27f01aa1bec83e875d165d010e84e845d104500de6b48e951ac5005e321860e802b329c2b140139d920c347594011802203ec0a380130a6e14d401b8045126a) (ReplayFast.packedGroup 6 0x774015884f10a620bc02b87a50b3202c40df8b111646089c8d441df8792048402585710ade0f6c1e78bd717960774968884e838351dc025c04b05a62f12019c3d7019600ca025c1df1732012c5e782c30ae615bc5db81e103821e9c3f781f3166e0a945e380a7878a029a152cbb703be2e640f082c30ae615bc0e087a70f4207cc59b81a317123ac40258bcf0f5a214c0ee8ddd17ad068e2b9856d052e068a0f9c04b179e2edc16185730ade077c5cc81e103821eb442981dd17ae2c240f98bc71f0a0f6c2ee82a703fa16348f841f3858615cc2b781df173207043d387ef00962f3c2b8856d078a0e242468bd103c7057c5b441dd8ade15b40f783cd0b7d029e2b8856d09220e22025c125009607745cc82d7176e029c0f784b325a62f5a0eec04b161207840ee81e303e62edc5c48bd70dda12cc25e82cf07c2162a0f9c1e103c62edc96a8bd680972da416185730ade077c5cc81c10f5a1ff42b8804b093a12f408ac3a51795012e16185730ade077c5cc81c10f4e1e1c01e804b166e00a4092857116922d64068875700f22c440b18bd1022a124c9668bc683bf0b7c5e2411b83e601d208bc4bd179600fc024805507824bc2053cb0903c207bc0f38b9917ae2e2416e82e3014d04560248ba080ab15c42b7849d097a2f2c1e083a080a7077c0f18bab000a2f5a026c5710ada0e242d183b9179612f48e9404b96121e0a024cb6900a601243c48b470226052459b404980a601245db8119022a2cdc1348b4680932d640248b3702262d1c08d8bcf00a62c2402580d5097d012e02983008093014c026804b009215cc2b8815f02b62f44588807904d22d1c08b80d3179e1d543ba92af09162f1a029c04d00a615cc2b782c300aa2f3c08d8117023a2cdc5a38bb70292035c16b82d916b22e640e087a70eee2c240af815b17a22c4403c8095255e0ff42058bc7179a3f5c15240558586012c02480530ae615c42b78055168e044c59b841f173207043d3814907a5107e02a8b47022a2edc1688bc487a72d64069875700f20e7e0ad8b10822305245ac40558586012c02480530ae615c42b7839f1646015406680df01ae2d6459b807b02321d5c5db87a705ae07045cc4055858601540298111161215cc2b8856f245610cc7bb849d09662f2c34c83a10ff61eac0e083d2873f01540298111161215c42b780bb073e48ac2198f77093a12cc5e5869907421fec3d5841f07a72e6416b8bb71f0a046459b439f80aa014c08885730ae215bc01081051c56035c1138b3702322edc16b82d9173206fc3d687fd073e2f2c1e98b6d1f11107e2b9856f037e070411382c30152006478042cb95220d6a047d0ad0c56023a12bc7310d320d7a125c62f074d090e13f857e8417123c825419f8a3e0b2a074c4f50afa138412b84630c8a0fac55c851d0c5603a437c8537083e202476b8d4b23b624cca9685df089a0004121868108b20f6c2eb92f51b1903a627a857d09c2095c07484630c8a2ae428e854124b211d40cf813722f23f34443820b04e6092a0cfd2590c5615f450783fd14e6279c485890f0c361c3c442888920a21e54421876509ca138c1b5865504a602dc3408fbd0b6e067c2c140e988c60fac31586ff118e2024343855901d228cc2ef8d4b0e9903a637f8809042a084c07c84630c56476c1d784c9206e5174012816902ae03a21f4c4630c8a18ac6a49066868f3274404425784ae1d443de425784ae0d1ca4984e0868f152453842578a92095c5384031a2724c2409983330061095e12b857d1572283c1a381cf160e0fa42a6434788ea15b437a8b07148a06841a3852504e2419462e87710b6e0fa48cb8ad08a9b149462e42578a9213844f382570a9a18c41d3454d942e2ae450e958d11121d941a293de84af264c2a489e7142e2ae427082570a9a524c50e454d8a3a18e42be8a0f159616dc2dc8a13232e1ce450045499572050c28e885e89f71f7c5a543e9a8d22bf21f3c3e707d21d52003c00724d5109e30e842689c32a6c55c861d1436109e0d080f084171dcc50e41958a82151455f416d88ba27ba017c16d005e0d2c06a90bb15722a940ca82079f9a0be20cacaa502da0d2c01780d5217618a4392851b032a11ec349854d263a29ec27d813321660204107826b1df226a20cad51f084d00be017814282db00bc0a18629032a2a9437c834d040e083c5b2930907c612ec10589fb068215041b487e1101205b47e48a7b02661c0a105c34d040e4c249bb8aa516ca083c31486f90a7e0f8c404816d14f604cc28f90e8840f26c40ca8ab9154a0d3429f862905f23f3410386cd073243ec28d8a7b210a1a4c1054207a30a224c3da82071559082e87d872514f6146c77c4195805e0d340a1874929f612ec18087ff2aaa263412a80a32afe35e204fd433089d00be552802f0416027ca21842707ca147c22e81950bf618b48598845135906561fe8541013a15244d689a90dca08ca04fc34d013e097432a8265041600bc2708aa5155a1b341cc90fb14f611740ca8b21060212ec2a08e0a832b18b436682650e761cdc91d93951e824eac87983730c9a065418084bb273238240358ea6813f082c04f8aa489c30d343ff866a841700bc32a8a751559081e4d8936713ed00be1058ab9154a00bc04fc09f069a0f9422e851f20164ef429d81330e25027e3288a7b0c62)) (q (ReplayFast.packedGroup 6 0xfc9538e73005a01547e28c38805b39140f081eb03de079c6fb8e1b1d0200b46eb405583623afc73540499b0e012402a8c39016a06bc73940559b0e058c0534053888639ca024ce791b0e012461c815b1b0e058c73e8cc5091e034c69c8cc501a201ec722811d00a639b401f83bf0ede07ac0f3804b1c36375c7358fd90afa126a029c0d31a7203446c380c100f6391408e81210896014c15a876f03b607bc4838e80809301ec7228e79023a034c69c8d870242015473684c900a64c0416a80cd198a10ec739807300561024735804900961dba039c0271c8a39e408e948d0092112c02592cf18f61da41fe933280ab034c69c8079004e01ec7228e79023a361c090928717ba00fc1df8055070a3e0c3b587790f1620bc04a83fd00ee01d4662948d251e4fe46eb828f0dde01cc91e8e810afa37dc2cf85be80eb0b5403a826880ef01ec7228e79023a0efc013803f00aa3e0c3c580d31a722e8466282d5093a035a02ac0d31a7201e403d8e451b0e04840f581ef00aa012c70d8e8100ee05c473940d79cf20efc01f80271c8a047441040d39b0e4a8c0a780a7835e425203dcd871cc64bd48db40779cd65234378404b9c8a079c0258dd680eb10bc7c24055823e035c5ee81e103de079c6fb8e811bae06e41114053879210ec739404f888605f473f404d85860b147708df6809739140f081ef1bee389c7404049807e0ad42258e6c800733140cd8e451b6a0bb4001403d829e34e2016c18d007a00b47228f7d1cc500f60dc81f917ba035c06c80dd103e08ec11c85d8805b0bc400c8021088248f2015cb6f1741007e32a899a800f07f42c693271ead00160168b3700562f3c0278b69007a2f4424780051622052c0258b58800b00ac5e7802d166e00f45e8848f003e013c0028b47019e013401d80490ae615c42b7820b000e1e1403b87f7164610fc08a403d96d200ac5e7804f000a2d1c0168b37019e013401d85730ae215bc0b18b11007a2f2c1d287f90eae01e40a78b58807b007c21d8bd5000a2d1c00f843f03022c8a015c02b178e007c1eb803c805b2da40a48b59003e00145a3817d02f600b2027c01f000a2d1c25084a317aa10ec5e5404d80562f1c00f8029166e009c588804d179e10842b78969000a2d1c9958fd71796257c2518942809b03141eb812b11ce011a00fc01f16d1012e0028b47007601242b980d3005215c4003807b164603bc3c287f70ade05f45ea844b0229007e0158bc7003e2f3c019c12f2911007e0028b4716d2007c06780d302222cda00fcbcd16d200cc00f8b590ac2053c5e8401f803e2cdc0258005168e05f40bd8bc517aa2c8c026856117a101361e48bd9263e2edc0028b47007615cc2b8873b02c62c4405a807909ce1d5c5cc8791048e15dc080401f8ac2007a025c029004e0e7c59b403396d22f340028b4700662c8c0bd8b59029e2f440248149166e123c5bc814b162100ce0028b4709422f540028b470946112c5e5402b80662f3c2b6857100560f141c4848d17a2029c0f18b36806700cc5e683dd007b4b945b440338ae215b401583c3070e10245888033166e3cdc2498bd102c62da2019c02b0ae215b409582b117ae0f1c1c39273179a10242038b1102d22f42016cb2308862f52015cb690fda00b4019803d179e12440158b36807b1fcc3d5803d0fba1fb40168005168e00ec02485730ae234fc05580c70176030402b8bab16462c4402981eb03ca01dc5cc8bb717121d5415680cf166d00f60028b470ade0f141e183c707762f3c5e68bd7179604bc06488a709e225e45cc8bb717262e22019c7dd0f1a00145a3803320962cda019c7ed005a00ae0028b47007615cc2b8815b02922c445ac807901a61d5200fc15f17a10016025804f00962da43c48b5901a200145e380490ade469c24e801f0ff20dc45e584bd179e124476180a6803f012c5b4878916b203440028bc7005a15cc2b887ef014e2f3c25e804d1796124c01f8bd10eae01e40b18b10800b2da40198b59009609a459b800517562c2409091a7223e008400f801900562f5c01e8075176e11043d191bf0f160152015c04b234e12740908269166e00a40028bab00562f3405b85710ade15b40f683cb0cae045c2de8bcf109e157c3fb8bd5074243545e540758032007c0108b37161200f45db844103d6068c8df8b8880ab4a3c5c4403d8902415c04282a30dd24b7a019c04b0f122da2015c04b00562f3c5b4878907ae3c04134802125de0e3420e817680572da41eb80051756012c02485730ae204844c087890192076c5ac91a7223e09a424e8019019a038459b802900562edc207890d17ae2e641e6803d00662c8c057807b1dc900ce2b9843f0bfe2f2a015cb370032076c2b7856d00562f5c0fe88a717122e6414b879f044e08a40548b2280572cdc00c849d16b20f5c58485710ade0f340ee884f10a21fdc3c387a107421fac0d18bcb17a22e24438841d0b210016025800507ae00cc5db8b69024226040b881db03f22f5c5c4802b179e077442887a10346013e1348b3680574acc09283f102e2076c0fc8bd700562e22019c1ff006500165b481c1176e012c0df8bcf07b2001403a811b17ae37d40fc8b89226600ae015856f0ada015408b804f0ff506fe063812103822edc5e680490ae615bc1e481df1a9a011c5cc81db040207e401e8bd71712) (q (ReplayFast.packedGroup 6 0xec00b821502521ae402c873b1b19016632180590cfd029e37f80d504fe1a8c02290bb00b621ec06e848706f60de400b90ad00a20b5499a8a890a72029c1958eb70d69029e19281491b19016e0df827f01aa029c85d804511f624f4372853901ca03f49a980db00b621ec1348117002e10d42ab84d0822f09fc06a80a711f6011437280fd127a03949a980db217614e4856805b10f605240b8866f1e41016e9e081fb1d96449c02d893081b709fc06a82b91f0e0662053c46901b609fc08f818d022e029c15c8b352766080c2e440a7823e063408b81bf04fe029c19780db1faa077c7bc836311fa09fc06a830310f209340d886b0831b09fc053832f01b61bfc21781b70d6206940c641b78dfe10bc13f832f1ef21c740ccc199031b04f407c41178dfe029c333827f065e3de406d81bf11fa0d8c7ea860f03be045c0db818d1669047e37f80a704fe0cbc06d808593ea1d342338047036e021422381a50a9d029e06a826b041e0d8c10a8213229a04e401280db01aa09ac7ea827f01f218342fd81bf0dfe213406a81b90d560df42348047023e029c94182b883730ebc26841a9829206a4455408581b202140d4c1fb057504a613f80cb0362408208fc0470352029c1f940db84fe035406d80e50dd20854109826b041e04a4034806f023e45340ed8b2727923c1496f81390d41047e06d820f01aa09ac1b140db825201a4038827f01aa1bfc7bc832f03c6047c0dc836300761bb438e80db10e6199ca788f72837309fc0388069023e06e40f183631ef1047e13f832f1ef2393408f887a83c709fc094806f037e1bfc9848b35031a03dc32382bb0246077c126866708ae10dc26841df888610fc268418da6123de411c818d1e9a53c40d6412984fe076c09482bf025a01a4038803b0cde19d433d86630dfe118c8cb8f4d116e05bc0ef832503c3357c6bd821d1841077e37f8f790ec24faa0eec6ff0612085401241db81ee21ea0e0d10102a60afa0dfc27f164a49d415d41b980763a920dbc1f503e20ae20d8c1ff0825068e15d82bf03f64b6a0c9c1f9156905c6065921080770bec17e8046805300ec014908082d3173c59a411d8602396a08dc2e71da504662b08c44822f17cc27f41158c8a2c3a088c1530449042685c94df00da3342082cb551c85040615b82bf04fa4b6a078c62b0859005e37d801681df362c42d8d8e81c3038466640e3859a0d8a070c48f1991035e1a28002811f190c04740d38dda03f2068c2650ef5033e16a89cf02dd03361a885a700050176280805c815b06d413240a788c6516a04ad1fd28b61a1203dc0d5059a3ac203cc645011101de19a81b680e71bf43a240658a6e27fa026c3190099018e49585e280af218403140558df61c6a029c61d01e1014630585b2809f195431a404d864a0c82025c6f50bc900fe0b78e3d02f100f6083810d0902038447d4033888a18f2016cdf919fa0b14724402b83263a72001cd87005600b467c800318f602b40bd80571871000e01580031cf200cc0a5814f187239f405a8e730886156c73f4033800600b467c8d3902fa39fc019816308864252019c02b187202d4029402b800600cc84a8d87005631ec0168cf902f600f2019c02b18f6000c73c802d19f201446628d8702f634e4019848f00ed00ce01680031cf233e401f8e6d09460144662804b1b0e0324067811300761dbc0198e6b0536228201fc02b005a00fa025c02b000639e401683bf1cda00fe21d946e8057000c73c802b1cfe157c739804b077e00fa025c0031cf200ac73f855f1ce602fc2ad8e7d1b0e00b48198cf900a2331408980290076012ca46841d1e3600cc967836f0eb24b84736404b800639e40158e7f0abe39cc21c855b1cfa361c016903319f210fc2228e6d09a2012c1d1839d114216741b78e6b083a1814924804f0c4e01cc69c404b805a33e40288cc5019e044c14d403387ae012a015c0031cf20194001844b1cda110c7398d87212a053c05d8d3902c630e4019802b000639e40288cc5005a33e402580cf022600a401d80790ede01341b782aa8097076c025812d008d0136014933f25d500ce05d91ce8057000c0168cf900a233140898e6b291a102401540039b0e4afc001802d28dd000e0018d87285e096c05140038066000c03d8e73005a33e40288cc5019e044c01d876f077a1fc473640339736361a001cd8700a233140018e7d092600cc7354003825e01ec739802d19f201446628113005200ec0a781631a7230e40be817b016a39fc63d8e6309d6222c98f8e6d014639141de81eb00063e0c02a8dd70f261274026810080f747b46c3407397ba48d422289771cc501466c381491a7200b467c817b18f601446c340658792014a02bc14b1a7100b60168d86809308a4266402d805a39e40d78e730092157c73f403f887e39b2016d1ed00e612f47368e73077a019401f849d02422f7478084bf04d2035466280292502028c05b94891cd622843fe87a91c8a00b408c805680cb3f140328d39009239fc0bf92bf18f501960328077829e39f2032cc3900ee146c0bb8077198a01cc082812100ca31ec73192ff05be4a047228df7014637cc08c82291ef6133203bcbdd0f0501ce0908109169234e40248e7f01c6521405d8e2b187e0d746ea40499b0e01ec72280d31a72012425c8b17251a331408c84eb1cda) (ReplayFast.packedGroup 6 0x1ba442b41b5805e295a0d4c5410a3e1d9c84c41998d9a430c5258750820706645308ad502060d3401781a928a626fc0d6d03f2b0506a60d083410ada21bc3798301209e28d46e286db04e20a740d987c30912433471f410383522b8c373835529f60a141a6852728a64d4c91d813d027226f41328c9d035a498c9b4810301060bba081c97302061c1a0d6cabd1f0a325a0d4d04f06020d040d492f5069a06cc6e281a115a906a61a0834d1ad9066656a920d27ba16dc4df81a92386066456c87db15c506a619d8273209e28d445487bf20c106662db8607238651a456c40e181c233346d28e9e831b52bc1ca933d012905c613289bd014501061ff80410bd905a637487310b62036a0b3c2650ba641041ab888b1b11051e6bf90411ab904ae8418a30825309e423d854b026e464c3cc8f1882470f7c0648046823f390c39d8e3a822f07a44ce4115868a366a089c349029202ba05ac651046102ce68e80b198b205fc6bb40af84fe3d6a055cd3519ea396203ec07d01623f940598115017101f603e80ab1ab202d463280af206a35a203ec0b3024635a40578c6500fa118c35c40ab816a31940578d690156525c6d840ab816a31940578d6901662dec0558673252206d46c740ab8ca604a408f8227016a31940578d69016602ac1eb8112815702d463280af1ad202cc094811f044e02ac089cd95268602cc0898daf1aa6045c64a40ab816a2dec0598129023e089c05584211e7615f4330858f1aa6045c3cf4129816a31940578d6916f602cc3298513025219ec339833f0846293a094c0b518ca02bca028d68823f044c50a843d0226285421a83d1016a31940578d6901662dec08f82110cce1c5a08fc0b518ca02bc6b480b316f627cc11a8d8e816b02cc6c780b901662dec08f40b3816a02cc6138b67022a099205ac0b3184e02d46d081238cf636c2089cb7b02260f7c0918c2701662d9c99686790402129c120823708723ec42ed412382262dec6c781231ad202bc632811f0171048e948932d094e10940da411f80fa092412289f2822f354c6bb829320d6059c6c241139fca02c40898115847a363a089cda1016a309c7f282011f5e3f9433b8db0816336840588c64822312cc21740e785a23b7a071c151022103768ff901f0cfd03662d6917f1131033e495868a8197147c568850d213a14f441140c581d22bc2061cfe712d902fe2708af0814f2b542e28a38810b29ec18a8a8680af194c02b40638ea2000a02ecca30abe328201dc2b904062cd2005c03b04fe008c0058ebb065e3aec8c086ff1552367408a8e3c8053044c014403b801609fc01186850c02035437f82b105764b5425b84b10b81002e01d827f0362002c095805d02a60cbc955902080bb002c011827f01aa1bfc02e84b7171d0176274800b80462aa401d91810016011429c815300b709fc3cb80d50dfe0cac19791dd055e183402e873d0d45002e011803b04fe06c48c080d50dfe002c2fa8b352612054c195832f23ba038c2fd860d042a09ac02e81c2801700ec13f914f0046460413f82b9010a016c10783250c223fac06193d10b1a002c29c8063019e334a042c03b02a6453202dc27f036202f455a90211ef100ee13f803b215a21dc13f82bb03624f44183403b84fe0afc01d832f041e030c0b7403b84fe0afc15d81b10046035401d8f7926fa4f441318feb00da4814183887304d64e5c1128d9d0a06156201dd18100461bfc192805b00762aa44048e3c807709fc01d82ba80b709fc15d805b0dfe03545ae84b71c9a3efa02dc27f05763f6c01dce4d16ba3efa011c27f0dfe06fc02d802300b24604042803b019606c40948b15065e089428384190a7100ee04280590046016c0df827f00763c1419782250006028c0ab821d185100ee02c80850046016c0df83df1e4209fc11280030146087461480c502ae00ec8804085819247ac7a781da80b3008c02d80590e9a0c342ac405980b219bc33d805b010a21ec16a87190dfe10e405f88c700f1021602c866f0cc6008c02d81bf04fe021416a82250dfe054c195863d12b10216011874d00b2016c337867b01aa1bfc5a890fb116e05bc4b98dd5010a4f040538079041e1d82053ccd7184e087462b408580461d3402c827f0dfe035487d88b702de0afc23482fd03f619bc33a802304fe1bfc042803b04260f5c8af40598cde19d4331802304fe03543a6872502be1a3c15d40238046016406c87350282029a06cd47d00b3008c373827f00b21cd48a680d902923d6a06cc02300b21cd402280d5217614e45448d8c80b3016401186e70d5a09fc02280d5217606fc05380dd01b2039c39e843b1ef248ec306821502523c14012837d28b61bbc0b440e78a72293a06ec0230dce09fc15d93c100b2011406a90bb0a7224c2053c0230dce016413f8643008a1bfc19785fb02523c1419f83df1e424f041f6816e80b3008c373827f1eb603dc8f540238dfe035413f86a30046051c241901d055e1004337850f002d008e02286ff01aa09fc3518fd72176016c29c80590bf6189c337832f26a6039c243802306f2029c0d68b34814f016c5988045187a09fc0df81a91b5a42fc7e78a7e80b3016c06a86ff014e016409189f080b3029c06a90bb008a14e437f864315123dbc02c94b90c7a318a02cc0a701aa42ec02285391ede2a242348467086e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab4547947303e9021624e874909d211ec37a80850a6e4224a3990c30d7e299455689eb15ce09cc28e8c010dba538a042c041151e4d3c1a680851499019604b909d105a1f2c413880f1052147c1fe834100ca032c075934f069a458c3128a67060a045a075c3fd0a3e4274413880f105a1f2c065849d0e9213a43218625105218a414786f501ba2ab443789eb15ce126427c830504e60a4408b834d1ba1032e24e874909d2190c314828f03660374556886f13d6458c24c8a6501d60d34a7d8cc1210d019604b909d07fa0a3c37a806501961bac42b8af08197025c37a83fd213a0194312882710520a3c23d8afd060a2754a298a7104e63e449db4065851e019441687cb104e01045228afd04e2418427c81b480cb06cc5784043802a025c03280cb038a063457680431571063600a81c500ca027404b86f5213a209c23d81cd10521ed40659367031a0754520945313a106361a0825d0319071600a80650196025c54d81c515e107565368aed04e648349ee856d0d9227442db93f31482470c57c93b70445032e36680cb03aa2a6a065c097093a050c22e80ca80cb005404b809d00ca050c020802f03b6294a032c53d093a137428e84e90286010c0328ec51d8e1cec74341f5862a299204ec093002a025c04e851d09ba07940ff853d093a0d3c0fa90bb25d207ec0a1804300ca39d476283370e764c3c52641fb802a025c0f2809d03ea0d3c85d849d21b6050c03280438a3a137429e804283eb005404b809d03fe147426e853d20462a6a04ec01503fe079404b853d14f6427428f882d0f9607d41a7869d008206d4020802f2176045c04e8a5083eb427441687cb008200bc34e89dc83df0c4427d41c5a63a03a204bc1c5012e07fc98e81f4831b1ed442090710bd254a204bc097038a06340208ad5150e050c22e8aa51db2433c40885e710823e520c6c04102e31d245714097838a1274020809703f605c431490a5031a280c4f48aa503de13a44514171812601040b8849d069e436ca21800300ca0cdc0f441fd866e000a0fdc1c503f5025e0e280411516025c0818a0a812f07140208ad7069e436c8528aa51666146c56f84dd1db20e0c04b845d1022000c116821f082107160208ae3038a07f4105820700822a94139828f0dee08440d98ad909f2088e3ea916284230104543814305b603b451a420784e6081c0208ae284171b34020908915c609cc103c749040b070c0a141fd83fa07fe98e809283fb12740e281fd00822a9426e8ae301262a1c2748f99066e1d241a7814308ba097436790411c2903b619b820904ba3e9c07687d7033621047d685b70cbd07f631694f50125071608d86cd0c5a12740208a8714c22b8c312834d217607bc7cc814308ba07144df944710ce1d8c2a28562838b0d3437c865120160d5c10787b102ce08c208dc04104090056020801503fa07140ff811b040b14dc1cc8a60823707fc0208aa509ba1b6424e811b0bd907fe366809303fe14dc844839908f61b642a1872714a61d4428e86cb0aca202c100c72b1dad07fe24e85ed040e42720e2c6d90a861cb44478f0d038a07f600a889b0a36127498e85ed0db22d5c02081fc802b12740208015263a17b40ff820103fb00bc5528a5308f607f2100c49d263a17b436c85431db2438c40541ff81aa1c9c1a790310a361b644f5910a83fb0cdc397401581261b642a1801529e61cb200ac01503e701040178a52802b1b642a1849d09ba11cc36581f30bda18c429b81fb0a3a00542b2845b101612ac1bf903683f70a3c0fac041020507ce14786d90a86010487b810283e3465451c41ef80820ba455241df8a822afa0e2d163012506fe2ca859b0b9a4ea20d9c6cd0c5a06fa0c2ca4d0c7e2a6a0b6caad14a64f74104861f22c5046e294910a808314d402041098a0201ea048c3f50ca609b2020cf1707ea0c3402081090aaa1edcab793730a2a1aec3568a5b00ce1d2427485451b4e4bd446a814d02962fac5968091036504260c281ee81230d3c98e864f0b0a22ac0a48f5b1fe216c476881090efd010678b818507ea0cdc02085552ade13a428a86bb0266444479c87df0126226c1a7846d25ea22ac0a4836905e2306a020c30d1e2e06141fa86f9008218a432291bb023611ac2748d3b06c2362c9838af518f9010678b8185028601045a8825d04120cdc50093df0a8a1f943f387b50ec64e4404889fb09ba15ac22d839b02d906160c28143038a1d243db41c5838a0ccc1fa8185028618a437c86450c1e081429a8f17061a046c9ed826d0a76077c139830f0f96225c2bc933b099e27520efc99d14b629c436c87e8838b06140a186290a6a0fd479a87250e921a9408d8516830b076c0ef83410a6a0c3478b8a5b14e215142aa84e900ce4f6c6d3814d1ced046e09d813f026614d478b8b51061a07bc08d8f9115a229c455c86f704e6444423981c30faa050c3e493b705922bf452286eb10ae020c1288af082370d0409985351e2e0c342a3818514b62abc17f8b410a6215d431d814313722b1c3148a77023506162a383410db21cb4448888f112a225c2f88f0d0ec61e6c3b290a9120a24040338a53168211cc79e81c50ad606141b48dff05ee41da0f7cb510125079e296852b14f5079606a809283c711740d441df86822d020edc273038734448298b4a837f215c2d4941e8373) (ReplayFast.packedGroup 6 0x50c3128209066e09740768a35085e11fc046819b04421ed43f28b4a800300045b18041150e2b540a186250d8e0e0c22e804f15b21b942ab9197076a0fdc00493e31f1500061a7804100021d440fe8a60800301045308209066e0004349869b15c62b54543869128aa1fd43e58f09112e16dc7f4919715b100061a7804104120cdc002800115c62b54363822b1469000619b8629069e010437c842f252a2a1c56a83831cbe19141b0804115c6397c37c8057028a03e45a98e67041a07241298001049900a600a800700a609fc1a780d500822afc543802915c62d8c372944311f626f4132804301fa03ec94a8ad506aa0e0c0898d6080530054003804100a62afc543834f01aa00a4a2986ed04d626fc02181b72b063a8456a4029802a001c029834f00822afc06a8727206202742a38f99150e0a3c51a91730db64d6c099813d02a6055c237910b112a225c17884e30ec61e6c3b287290ad2060c1b6845f04b608740148c1480a7024c020834102062afc54386cd00c20204530834d00a642ec0a1825d08ba059c7098ff1028d014e0208103010229841a08ae30ea2551456c8053112e1d940a28ca9207628d4a2989be81030104040954515b21f6c0b8408184e60812030c04102063d141a68a6104e6081402091630f96225c081954515b2420c029cfe915c5001e0408061012e514c003851f002a014c05094fb13721acc0a140a189d201042868dd50ab2072a029c08100c2025ca29834d000e189428f83e508ea0104050835500a60a3c05f814513aa29d414c84f70e122bf2029c6ed069a0a1404981e5008603945788053036d0286376828506560a0c07d81330d9a32ec416876501260d042138af129f64f7c0a14081800e4d4400380810c6629c2040c007002a02049a88a5a8103001c23a8603014d01860038475010201845b180a680a7066c0294061800e18cc00a8ad1000e02043198061015e1abc050834b147a032c578805303360702065c34b01aa18941f286f50df218b453a8afd148a3b744ea820f118e44040df8139034e0c22050c0070c660282057c007010218cc03084750dea02bc5748af10d8e014c0cd80cb15fa29c452286df04f24fb2065c0d5069609fc39880e501b603f2057c007010218cc02180a08023004424082a880c3001c040863300c202845b18475014f078c0a140a1a6a229c2030c0d5002a0d2c13f80a100c20a1c5684061814228f40a980610336014c56886e900862bc2050c27f069603540208649217642b47aa80a10bf618b419788d702d232fa050c0d504fe3d541a590ad0dc6192402086f90142477407e9027197e391c46b870501ea171c89393c115090286050834b04fe42b406a8f5526d642ec3248041027204f41928cbf055205a2050c34b04fe42b406a8f5526d64c3c8ab923b22de1c5409c89828103020404bc633000d02060498007084e1b2c1a0862507ca11d437a80150082020404b8749000602841a680a714c902861a0874900060c04861816502560bcc6bc40978c520d045788a450d9a06cc57e856f15ba1b7c76e87d5053a2754830819b14e206fc46340818286001c22e804d88ea06a2021c62d046500ee19b803a800f001c0218093009a01963938184809b0d3c06a8a9b149a42ec19b8143007715040f740078086024c1a6851d002a29fc0328097000e00ec37680a10486269a01dc01514fe147403280971536005453f851d00ca025c13f834d186204cc88040078a3a019404b80d5000e42cc1358080800f001c28e8065012e0d3423a813302a621ec01d86ed04862a6a01dc2f1069a09fc0d893cb278242943328aab07c613f493b882c800f0d3428e8065013a025c13f80d50c96008c0038037007642cc1358dab0562068a01dc34d0a3a019404b864b004602740038037219a4ab437c815310f64b6c08880a12172315a003c51d00ca025c23a80070266196c54d40078996035413f86f90d560d3401190b323ba45bc07e860d04d608546d586ad00763eec003837d05ca03d4026409d84fe03540af814f01a602ba04bc27f01aa0d3437290bb28be23ec0ae80fd01ca09943448355022604f40a980db01f221ec0d292db060e266c051873b006d019613f80d5069a46ec51e930d261e18a4a2f8355022609943448d6680870194365834108ea1474021801514fe050c1a6825d00061d442a0855725322d12021c01514fe025c54980430c062a6c1278a2928a606b44d14097869a1bd404b8a9b0e9253ec3ff8a29058e268a04bc3410dae18ec29f8ddb1452514c3f489a2810b14fc6cb4065862a2932021c28f03722a3a00ac49d0086005404e80850e9213a4321828f0c5201942be80dd00820d040d08097069a00bc26e8dd0812f005404b809d008601940d08341010a032c24e874909d2190c14786290afa03740b684dd1ba205940d08d4e819701043a480eb1f3212742748643051e18a42be80dd0e460ccc1a6816d09ba032a075c643051e18a42be874901ba127429b9473211613a4199816d09ba1474065c1a11bbd0216032828f01d2025a032c09700ca021454d8341012e0194042828f0a6e2bc41cc8a7104e6032c8318afd0ade11ec37a8f91157221a428e88130401032e147847b0dea127442b8c851f222ae46cf84e90daa1bac0cd851d18020a745224085851e1d2404286e310ae)) (q (ReplayFast.packedGroup 6 0x7360e6811103722b440878a5b0d2e26e4582863b158e4814a1484631462268453f41cd822207045628fdf11121d947ce811103722b440878a5b160a07040888ac51fbe2214421810f14b606e456886c1293e28c434b89b90c762b1c8338a23154106e655081b90266043c52d91210221072e2aa8cef2b2906e60878a5b02220ce40dc8509157d06e60878a5b02221554aca93db15421ab428d86c3253a400482689b906b228c2087c11103962afc29090ed041e072c55f81110dfe0654087801928be205c0498057068620240dc8a7f0fc22b347998133227228c20e5c1cb0aaa072c0a08111038a06b44dc86c52b31072e5688547021f043c44781c10371071600c917683830d1408841b9a02204448da8aa0821f2b44623935b230a2b1c51881cf1371042e7e490110d1903fe580808c80b30d5485c80690e0d008675d8ce90c21006600c802100b21b9c0e084dd145501660e0854500b23b2439e8e8c80b31ccc39a8e88805b14b42908a2680431b9427440198dca13a40e681c10dce1b9400c87350a8a03fc57f8ec9147e042c91084dd163e12ea00cc1cd0dce1b8c37286af0d3e4ad402b802d007a043c2d2807100d2008400c90ef066202a41db860d1ebd00b60e692b500ae106c0e286e70dc61abc0dc805925ea54bc0eb81db0656052c0a794651f3200b202cc1b9039a4ad420d86e70d5e077c194923b065604e402c855d0a46072c053405980ae01640cd83010e95077e20d857b00ae05646aa8f991b1906e60e692b500ae106c0e086af0df6083c85690ef22ca20240a6855d1f3227d421a81b883b7059401681d98a4214ac552400980ae00220eac349001507360e687330e7a1b8c37286af22ca155405380070011073639981c50dce1ab40e681d50a5a14842958a7b22262a920eac3490e2204720e6c7330e7a1b9c37186e50d5a1abc856923b065616940ec8dfb0a164f049e483ab2292172c0cc89df1d8d072e30685fb0dc61b9405c8429085907160e287330e7a1b9c34f81cb00aa364a0e5c1cb038a1ccc39e86e70dc61abc6fd8f4d11e6059c72541cb838a1ccc37386af06024f047a78349215a002c0ae41c583821b9c34f81c50e6a072c07f8db100aa345a0e5c5450381071620d81c10dca065407f86e70d3e33fc02a8d8e83831b9408886e503821b143738575068a07120e0c6e5038107167fe902e838304441a4834500061ccc39a8e610836077a0dfc6c314f505b632a816c837b375453141b98372343424f8d12837306e476284a51d5106e624f8eae836f059406b41b5828e000a0d9c521236105760ae85b483630ecc4af413187c204c402341ad86920aba01fc48f005d0006000803e8353000430441a780021ee20d2c0011fe9068e000898683430004579419d800228b20cdc0010379066600089aa831b00044cf418b800237220c2c0011d6d060e00089d282e3000492c416d800220720b4c0012a45059e00093be82bb000483f414780021d320a2c001146d04ae0008990823700044dd411580022a62088c001159d040e0008a6e81f7000452e40f980022b8207ac001158103b60008aba81d700044d940e58002291a06ec00115f5036e0008a4281a7000458340d18002275a066c00115a5032e0008a72818b000457240c380020d4205fc001143902be0008a08814f000429c40a180022ada04ec00113f1025e0008a54811b00043684085851a0092040c83f0a063a62030c0010b4d015e000875280a700048d9404f812609cca80404ba0b23ed2021c0011e8501063888998805f000408a40298002033200acecd16d63b02008c0010e9e0342003c62b0c8a001a004c265136d001e833818b07d1000600080071572000400a8aa1008200040178a530c06050c020803b1549001e0008041154a55ec0f94005866e2d0a000c0050002005498e8093000e0c5400487490c8651cc2e8855714b5002698e8093068214dc28e814304ba002429b834d21f6385c35390ad04c9002631886f914b60fac9628557015a1504719400780024c740498537000a0ff40038009018a0e6418a8a708013167436583410a3a11d429f80850dae18ec623856504ee09d44498891111e1ebc418875b05423f2406184f70bde17841f38581100a2d0488582f509c61182003c00500024c7404980150a6e0d0400380c50a3a002436a8043194a0044a39834d0ea2012c6e981a100522b12025d23d23fe4152008c0c50a3a00542f5889310860042021d31d01260d0457381a1008632945334043a63a14dc37c9473069a1d441a38dd280134c7404985370682001c062831d0a7e147423a80430aca28ec57380090f5e514c9b389c880874c7404986cb0a6e147423a80410a7e012c2b28273107a00441a68e7b0ab200a6a3987510c820eb429b8631074e3b5ca3280b903760e42008ca5b2872265a003c0930732430c3a88007001206640dc86eb15a20c7451840098d962bf453382730095001e36a819915fa39c453340058002005429b931d000a010455f809315c6040c1cc90c314c21d443ed81b915b1001698e80410e4e024c081820b0235000600380150082014c0148abf069e00047a280050ea2551431680410df22a1c5308ae315b2189410483370c76067490b87af146a1bb4217847f011a00440cd805716320882002c62d00821be45b18a8714c2) (q (ReplayFast.packedGroup 6 0x14bc0a893c2807b005c0238b49139e16940348ed104ca0b7c85c803d0aba097c7238304807b005c4e780690b4a3b4485c82df04ca090c91882e1008e2d2437d85050a0e29f454881ff00c202040cd8d5d1b02355c62d822913bd005e02382430df6405c912847d09de50fc06f80751c9a01cc0348fd5007a3a6c768923115220184046922d04764b3c78b8507029e055c0ac8017195602040cd825f00a235746f48d811aae316c60f8e69009101ce1219225008e13bc80b847d287e1bec90f810100e60fd40a081e90596018404681ff01020fec916823b05624b3c406859680e70fd402384ef01be090c9128359020e01bc0e28101202e487c726847d0df601d4a1f86e50a220564039804100c2113c21f818080e70354039828106e60a82080c243244a011c277847d1c9a405c90f826304be00dc2ae844f0a0e53341b28080808f0c4427492ad008e04c49718125025e11f4aca855308fa533c13182490aa6090c91283f5002e1c6412290b8808f0fd437d84e90dca090c9128553008e0aac15b912d08fa43349568511002e05040a9823b011a2a9c0808f9300c235b40208ed115222ce215bd4d109d10aae274847d2b29011e27485530c1a44b45ce85fb048613a42a9847d0c1a14642888153244a0e3c37290cd255a0c4c1558bc9008e42dc09284d9264a11f42a98243244a1b9437d8033060e035415b8593154d0c4e2748243244a43349568b3c8623090c80b84e88503056414042658dce0992187c55d149e00cc21c85fb049e00242ae8a4f19c60ac201ec0d50da600f2186c6ff030a48ec14c4181823e31dc0c08d6d223e33ca184cd231b4e05f466e430780c2335a182d37301b10c0e2a080c482ff00a4335817f06a644e40a68d9282ff09740518233216200a4004866b066601047258367047a44243f087df18f234dc8088ee902fe06e465e80d2838f071c3af42ff82821bf4299805f05150bf61158c8e85f709fc06a82f7127a029a17bc00900890b6e02182da85eb09041d3404f82260752020c71105ea12ec0b38041009e2892020c167068a55cc8da857511124a643b2903d008100e62a0803885eb12ec17a871102ce024c9d3833d2ae62894a62810e85eb413c9d384bb0702059a004c6550011050e32a91c88023195400840218042050a074c0e90285081e32a8206819303240a141cd839a050a0f4c1e90285076e0ed814283bf077c0a141d583aa050a0fac1f50285057632a815c800f001c0a140238046050a0eec1dd0285005e00b814281e303c40a140638caa018a047c08f0285025604a814280f301e40a140ad8caa02b2179c4c302850bb6594814285d319543de4045808a050a173cd5502850b96850814285c717040a142dd8b0e050a16ccb1302850b5e851814285a72c2c0a142d195d6050a167cebb02850b368218142859313cc0a142c79986050a162c6551fe10ae66d58142856b2f940a141eb83d6050a158c9f502850ab6657814285573d840a142a99dae050a153c933028502960528142854b21e40a142a38f66050a150d4e9028504d609a8142853b40940a1429ba8da050a14cc30902850a5e343814285271eec0a14291a8ca050a146c84702850a2e4048142850f11dc0a1428390ee050a13cd205028509de1d4814284eb417c0a14271a0de050a136d067028509ae7fc814284cb40740a1426184c2050a131c6770285097e33a814284b719cc0a142518ce2050a127c66f028509363368142849319a40a142478c8a050a121c6430285090631581428477189c0a142398caa0992119c6550ba508c633d8142845b11a40a1422b88c6050a112c25f0285088e341814282ef1a140a140b7814e05da042c53f016d015e14580848013002402b821c84070d140574201826e0c4a0f5c3eb03d5077e94c81de83e7193c0f941b188fe06c20d6c141035902d61ab80b48263080c09841eb8c5628ca05bc521040100e629586c3068a1c2c44387630ace13942b488890eca0dac1b481eb016e00e2110c14108c9002e0058002843b006440b405d80ba327a06cc64f01b1073636c81cc807f09fc15c400b9b2605240058cc7029e3a44896803f1d19002e10883332476002c6c9814b04223c0c6ec400b84a621ec9be900d1c46002a108c0a30422087461d42118422364c09687c484231e0472540f38b4a23aca5b40bd9f0603cc3c593f90b5d008601080bd1d75082e1359208831b09540c640e991161a12064c0c901d1081e02b80a281d3031c05d8dbc8063081c105865301a6188c1a48093040a2b8c8a988890eca2ae40748af100623ccc522403181a644e401883e307ca0c7c3178a9a84170814571852101a5081e1028ae301a614844ea900101a508160a08f15021e2ae42a2957101a5035e0b080d681c705240714201868a042c64c41ff8d4a53320c3c349000500e62a0810b106615a41e481fb0f3a1b0c8da911b1106118440788070f821db499f8039030d07f644488971e2107ee41688890d19016e0a086150692016a0fac1d5022645ca0f9c55708a907be90e958c819f1bf444080ce83d324ac431415b82b6058475841e5880a46120f1c7391549077e2ab92c50df607a452684631012091483641db8aae41ba0ebc4750a8211e20dccf130125044632a8008821f04440878a5b03722b440e68fb3028507360e681b9028d) (ReplayFast.packedGroup 6 0x22c14293531cca00ac053803504561252015c43b00560ec492082b8811701cc1808d6e80f70184004801300f50226030813900e6002412180190e8e4a3468c8081860201046b7407b811e029a039c0610d520c941ab8355060201040398081030a01ec94292ad19bd01ee004801300f50206030835500fb01041808d7880f7113c16880a680e701841aa804106020d5c1928139027a002412186a91af206140398179017227cc04f407384d24e9418793c680cf0024671866a80b74bd426940498586001a023c6ed03620bba01bc547060500d61458087015201ac0368241048e08ac1f58927179203c4148803504260c9c01b8503027200941c583770bae02347aa90970d4500de1458213048208ac1f580f105c60dcc09c81dc806b14cc045402f86ea4a5428b401b805e000a003c00d0036001c37394ed253a14ec01b86e700b6010c00e8035008e0bdc13781b92b32221c0cc89df21a1011e1a28f990bfa00cc86940358df644e4984945f205a083c01a82f5029a055409c81c9247a3e646128251053100de373805b003a4a7429d802d868a00b48238067205e221c3b181d90acd00b60d98027954a55cc0874007801a006c1ac8355003a1b9c02d834505b6001c0f3802720022a94ab989b4800f0d541ac822b048200b439d8029000e000c14e86d304f2099c17e402d84561bec1438271052e3d1c14d82cc803b4b141ac8355003a009e29090010366267200ec01d0dce016c962835903ce0c5a00ec5570dce4b141aa908300860d6432786fb03b608ac1458241055a0a1c1538f47010e0ae404482971afa0a249568589098a09dc10b401b803a006c0138043001a0d140d9854103f600e40ef876506d609544ca401d804e007451a401b804e00740068345003628d408788bb1451006e00d8027003a003417b8a25036600dc517401b801a009c021801d0092006c96281df008e0d6a00dc0410602009c021801d001a0d1400d8d6d234e01cc0a7814b1c820a44016407396aa047a00dc041001a0d14039851b003501ce0208301004e0074006807303b235d2039c041008600741a28161052200b400dcffd0035009e00683452106009c1808041000601cc6bc91a7029a059467b8d371e4a396c0be80778ac239742218e52804f420c006807500ee00240134077801a0d1403a8077146a06cc45d8a25008a28a203bc00d068a000c03a9083145e06cc1a48a2080e70c0402094a880bb097c10786e70bbe0f542d588b30cfa22ba006c0db00e600340048043210621d427481a51b52050c1038259133a4644075400d80ee003484186e7034a13a41418eed00e604dc03d805d0da501ee09b8d411b52024c0a6833500050036039854100ee0034049833504e61c34050400d80e601dc09b830b0a821b9c03a864f0df6035413e807b09b60694962855706b201f47cc80a7102a350c91a800d049e245a03ec557258a1bec14581db04ee0b9c043880d02d501ee369847101aa04dc18585410dce193c37d807b0a363e6414882410132245c2548f4f02b501ee2a0908d241d01de039854100ee1b4c238810306aa011496281a9034a483c9ff883280ef040c2a0807506aa0a1496281a50126028436584750a3a55dca1e8835106604cc4078fc9135e0cc424b81a70bf618341bf822b0f8d01d60098555003a342a039c6e700b603e202ecf6d1a81016e00e9478809306cc020807713b1011e1a2835500823ff40dc403d9a561ea468d4037aae62a92013c0270366078c517402794421ce450f401d828e010c009401b84de1c2a00bcd2d19da05ec63840138aaa004c78a8013002e072c013801b12b20b7c132801d01b20b1c12f8e468037004c01384150dce456c76880170396011c37d80b91e2a56549ed86a50a3600dc8d682d513e205bc0378069018601e4054816b0476006a01bc3090067069480089de804f004c00b81cb008e1bec013889d2996010418085f91a3a113c01980b0804f004c00b81cb0df64ee40798959004e093c01940278026005c079895927720fd40e5801d0df655d401383011d96016c1db897b01ce0924723402780264d2c1fa9575259e005c07989590b42305c01393b92b2a1aec35293db0396011c37d93c50082016c0b5897b03260a941248037175a37ac60e8e55278a29240208365051e05ac74c82b3017a017200bc01327b6004c00b8165055d005e0b28013002e057c01e804900c100f6356848502be11f491580130d7600f4024c393025a4c7c8f582c6807b004c0b187a9020a010476882eb2afe48f4087854517d5005eaca80138026378c009826b029e011c0ab815903c208c407740138092053c0238017007a012412181410a0a1bec009873f02a601cc0ac8ed100f60c1c03094df010101ce283835b02b201cc12282b1010219740e085451b4d01ce2ea865d19ad004e0238017007a1cd40878d9d0a8a3efc21f8012809300f40248149028204fc0e8814d00e6063c0cb8075057e1ea2039c049007a050409f807d00e64c7c1634073809200f40a0813f00fa053497a814926e6011c12186fb088201cc030823b1836200c049407d83a2090c37d8f6f00ea01cc1278b5a80eb1834aa38f7e80e70fd43074049807a005c02386fb149e15740cd8619149e1574127825f006617546338c63034a07b41e6855b0a560d1403e8ce11b0a)))) (q (q (ReplayFast.packedGroup 6 0x150400c8005003a1f9c00b8349008a00ac25688270be20044218810e802f010400b8368803b15047e6881b095a10c4015801d021d00660038005002603e408180a10412075a003c005002600640ca8019000a004c0138345003e0064002801303b2001c0fd810b05861d9441983690ace0104a2f8032803f00640028013032a00b200cc3450031004606a92c50aae1b9400293fb06ae008c398827f05f6120407e8659022604f46318011255a02a200cd2c50aae1b94002801303b200649fd801d014e007c06a834904fe03f4089940c803f0c040208e41063602ac6ba81af225a394200ed2c506ae155c9fd800504861bec0ed82410456011403c8af506020104956844e80334b14002801303b200642a0820103be00741ad4019a58a00140098aa5236a21f479c801d000e0d6c83081de802f0ccc00b400f8856003a008c55d030a2aa2007c903005500261a283410345001600f801104ba003c002800900860574051801904660ccc98493b30096225c3b28021006b06946d4401f84ba010c63f80a2802309740048637003e1d7c0e3889310820042010c4d306da07e401f8166802316dc0078005001218dc39391972a520044015824b0315007e2a380088033061c01a4005800a0024393825d001e0064199806119c600440518c0900b6225c6c9876506be08f41b6892b04fa033c66982f109d2038c15d401996820022007c009068a2d02002c009000a29840048005001218dc40088970eca09741b583450205002600780190012040c8238b3e801f0064007800680330064010834500c60d2400f91b511121d945a58a70803f0af452b401980a2016c0108ce31702007c22e802b07d6116c06a803b0032364c068835f169e0c8ca51823d03ee468c22986ab037900ee0768ce31702007c22e802b07d6116c02380cb0e3e194c6c980ad047a070c5a5803b1b32114c34a87e315c614ec2a883970be23cf4066401f8042338c026801f008e013c028805b1b46364c5c0829f046a08fc6d991c3082e45840d0405199c61142027cce3009a011c068871f04b2050c0514047808e008200fc04d0042007ca488066809b0084076804f0056007c2f1804d15c5013e01080ed009e07dc8b98ae3060604cc28e93af0ad1013e072800f0195011ea4882e8804300840218028804300246718021006900f68169139261205346d6401f803e011c01e802b08ba013c6718ebd058a36a2027c0cd09ba03b201ec01f009e11f41fa8551299a00f2027c01f0056032c0cf80c4808f007c2748191007b05c4031401f809201d400f403982361374075401f82da00e40a280f502d2011c00f810d007a03d42a284e90b85011e07a85450056117427480471d72137c741404781ea00f626e8aa4807305b401c80fb033e00aa01cc00d005600e40948116807300ac30b845d09ae4272015c02b022900d60bf8002805700d40158a9a806b29ec01a801300722a1a01ac1bf00122934a038006805700f4032820f0e4e051c015913906a6524481681cf028200d443e8ee9022a3fa47488521150500ae39381470056019408a8047068a013c43e8ee90a8e20ec514404f84de40ba023c04f216500f608a8f8d134500d608a826f21d60452015ca7b0a8e07bc08a401999c6089c12c83630146050c6c94001806a005c0a38061007a0064015814123ba0cb41578047000255fc97a81ab0fa100066698f850001011e35c93cd02220b3a01ec13d042a0cb2015c02b014e00d600b8147003201840ba8067007a364cabf8034807b051c03086a9006a55fc149814704560a2c1f582f3064a334a01ac14704d900ae00b814700c20eac01a802b0f02018411c82a28057018400b83ab005600d40a38365014655fc6d64035828e018401a87a9237a4f24051825d054600ac6d6403580c2396c1a2815d054600aa010c345068202fa00cc019002e018401092352afa021c1964021802e051c00c806100424cdc85c80a3237a3c7a010c147065a014408880208033005c03093090602010400c81471af10066030930900820c0400b8147257e4bd472b8019029e396c2ad8076803347749dd81ab047a028c10c8dca802f018435480090032005c09e8035246a02ec0e290ad041e023c22487b10896062435d805704760fe41be403580c2002400b8139006a071410e820f016a09441864035806a012402040358032018400480130f5255fc1a28341040604ac2a082551c0a028c0c28e0a802f006403080090486004c35491dd135e4ef4180804125ea55fc0d58035002e06bc02a91a70d4e0cbc30681f2806b02e405d8af50312090409380b6802f00d410c8016806b00f4635817b19cd00660308019135e4ef41808041008e09a40b780b9006a02ca023d3c5006b35bc0c28d7880330184004801300e600d400c9309011e0c040208e4900570d048014019806a01840398081258a04f409c923b004a006400482430e8e1d0414293531cca00ac0238abd05de46f402e4047827204f40048243139e016416a8069092a05e4115809a806b018409e813900e648ec01280190012090c3a0808900f600d41788041157a22cc9a98047139e01bc03481d300bb0174041404788fe48ec00c800904861d1c00982850416011c26480ff014d00d603d815700c204f409c80732476009400c800904861d1c00986a9258a) (q (ReplayFast.packedGroup 5 0x29c00ac00505f23f3429d801f0056147c6408db7002a36b423881330dda0bb490f84d50d69007e00282a300510056020811c800f006c26d80090022001c0138015000a100c74980c925ea053c0b28163243e322c55a8c4a802b001429f80151d9a08ac35b401b8012001c00580110036007c6d492f5007200d4057827b013900e6002824700da08b406380bb01823af416b826d1f3622940154035800a3d3c0c48e57024e332c14a800302ca058476382911f31007e0028013095e12d425c80351a7e364c5c081eb003e028c0148039031a029c6d6403986a601f200fc029000a007c1a9822525ba01046bc401fa90e007c9e482851d4900d6002824700da01ac034822d014a00a437f81eb005600d46c9801f0d7a00e48628ab511da0b242c48fa08073001416b808c806b0014a1792bf05c9006e0028ec91b62032469f400b800a002c0ea8027003600ac120826d07d62e040108d92804f002407c401b800a002400581d5000e011c4478fc911860112005c00500120044005829d0056006c07b812d163e03e40818f991635006e00291eb01d1002e00480070036009c7498013000a002c94084c91a5e0b92005c00517c2002c2ec82d9257e093466a821102ca00ea013c027024200d2013c0050312222c06480bb04ea0b9400985f7098e1304013403581ee04b458f801d003209f40ad888120924f940b292df001d006e00292f50012001c11591ed024613c40d780f7163e006c00e88812092011c0b286ef111e038478680491549006e0058e9308861762004c0110a8e006ca62802d006a13a46d481a3001232a40ce949903ca00e201ac01107ea006ca62912b006a4bd40a08547034a3b240218003075647740b181ab188a087c6f04043800a531489582ff005605040b08165063231148708ec70046103420584831d3e0b0475e4035844251f474681650012000a00dc043005600d4a758005225600442a381cd034a011c88588950a521d8c00d856b02c2102c08c40358022151c6d8855109d200d2005c00b1b25010e00283ef0a66090437e824704da08aca4a84e9026a00840218ab2805b001437e802d03aa06b430a947d0692057c08440498d3a025a023c01110760044623872d230a037436c8182808b12b404b4043800a09042999431029608ba016c005005900de0f889d8800f001c01b403f800e0812018c007006100ee00381b48067001c571402d800e07d2013c00704ad008e00382d28043001c546401f800e0d8a00ec00706bd00660038360802f001c5384013800e1562008c00701a5002e0a6800a801b051c003c049000e00340038005002603e400380a10a3a) (ReplayFast.packedGroup 4 0x4e00c8e908023001c00980110002002c00a800f029636b200ac45b000e004c0a08f170002002401586210016043c02987208027001c1fa8f170002002c9ed8013088636b498386b48027001c0088001001636b406b800e8023001400380090022024411d802e80230014003800900220984009801504760e54a25807103122aa200ac00507ea091c37e8a770efa4f3c0b94013800a0044003814107ea1bf412d8021000e00040058e9080230014003813b027e004400982dd14ee0092009c45b000e050400080090056188400593730a76014c43f4011800a001c0048f17027e0044000800b02ee1bbc0518c4904363792008c005187a01fc9e682b5014900260028247048214cc004400b800a091c28d852d00560904004c28d04da0aa41488135046e08340dd81730121001e0038001001200cc0d98016801300141a28547010a07f43b2836b04a609b4015852d14d621f42768a60800f0014000834500060d241238623000e151c0428f8d03fa1d941b5825304da00ac2968a6b10fe221443e845b10863ba4111817726b608ec2db89bf007a00da003c001068a00c40014001801203e400280070012004c29d801b09b6002c0088047112e1d9400a851b0b76007c136825306d6040c19982f50001007e00380110012002c00d84db0026))) (q (ReplayFast.packedGroup 2 0x4c54884e919a6043c22590be802b364c009c00f036e0002001c011001e05640298002802300140038001001200ac310800b298a00b401f854704de07348b3400f8002001c00580110026001400880071e2e0004004802b0c42002c0a083ab00be4f6c6d68333004614ecabf8161047621fc04a845b001d) (q (ReplayFast.packedGroup 1 0x5947a783928003001c001801300223c5400080090056188400584e91b3a043c029845b0e41004e0088015003a001c0018f150dfa00a406a800f0a02) (ReplayFast.packedGroup 0 0x68005000e003c00880290006004c000815f0192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34192 : (runProg 6 (evenMask 217) (s34192,get4 s34192 0) p34192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h48 h60 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34192 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),Z5389,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1929,Z6673,Z1929,Z1929⟩,⟨(R u117 Z2744 117),(R Z7626 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z5679,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z7015 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R Z7768 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z517,(R (R Z4409 u60 60) u124 124),Z517,Z517⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5869 u60 60) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2322,(R (R Z7264 u31 31) u64 64),Z2322,Z2322⟩,Z3158⟩,⟨⟨(R u15 Z723 15),(R (R Z4722 u60 60) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1726,(R (R Z6348 u16 16) u64 64),Z1726,Z1726⟩,⟨Z2581,(R Z7448 u16 16),Z2581,Z2581⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1098 22),Z5422,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1963,(R (R Z6784 u16 16) u31 31),Z1963,Z1963⟩,⟨(R u53 Z2761 53),(R Z7656 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4200,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1313,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1313,Z1313⟩,⟨Z2196,(R Z7077 u16 16),Z2196,Z2196⟩,⟨(R u121 Z2931 121),Z7812,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4508,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,Z6050,Z1484,Z1484⟩,⟨(R u48 Z2351 48),(R Z7299 u16 16),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3207⟩,⟨⟨(R u22 Z882 22),Z5254,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1789,Z6430,Z1789,Z1789⟩,⟨Z2634,(R Z7476 u16 16),Z2634,Z2634⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,Z5505,Z1165,Z1165⟩,⟨(R u103 Z2011 103),(R Z6868 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2833 117),Z7693,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4260,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,Z5794,Z1340,Z1340⟩,⟨Z2226,Z7132,Z2226,Z2226⟩,⟨(R u57 Z2951 57),(R Z7841 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4608,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z6154,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u48 (R u15 Z2405 15) 48),(R Z7391 u64 64),(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,Z3259⟩,⟨⟨Z941,Z5290,Z941,Z941⟩,⟨(R u4 Z1828 4),Z6526,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u60 60),Z7509,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1218,(R (R Z5563 u60 60) u124 124),Z1218,Z1218⟩,⟨(R Z2053 u39 39),(R Z6941 u16 16),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2891,(R Z7738 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z427 65),Z4324,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R (R Z5835 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u48 Z2249 48),(R Z7199 u16 16),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z692 78),(R (R Z4684 u60 60) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6294 u16 16),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u48 Z2465 48),(R Z7426 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3335⟩,⟨⟨(R u4 Z978 4),Z5334,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R (R Z6600 u31 31) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R Z7560 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5395,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1937,(R Z6685 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z7637,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3879,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),Z5685,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2138,(R Z7033 u64 64),Z2138,Z2138⟩,⟨(R u57 Z2914 57),(R Z7788 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4416,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5914,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2332,Z7279,Z2332,Z2332⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4728 u60 60) u124 124),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1736,Z6361,Z1736,Z1736⟩,⟨Z2600,(R (R Z7455 u16 16) u31 31),Z2600,Z2600⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R Z5451 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1971,(R (R Z6792 u16 16) u64 64),Z1971,Z1971⟩,⟨(R u117 Z2781 117),(R Z7666 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4218,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1325,(R Z5767 u106 106),Z1325,Z1325⟩,⟨Z2212,Z7085,Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z7823,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4566 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,Z6094,Z1495,Z1495⟩,⟨(R u48 Z2359 48),(R (R Z7306 u16 16) u64 64),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z3232 u64 64)⟩,⟨⟨Z905,(R Z5268 u106 106),Z905,Z905⟩,⟨(R u103 Z1796 103),Z6450,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2648,(R (R Z7482 u16 16) u64 64),Z2648,Z2648⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1175,Z5523,Z1175,Z1175⟩,⟨(R u103 Z2018 103),(R Z6880 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2843 117),(R Z7701 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4276 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1364 u31 31),(R (R Z5811 u60 60) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2233,(R Z7151 u64 64),Z2233,Z2233⟩,⟨(R u57 Z2955 57),(R Z7847 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4616,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),Z6202,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2413,(R Z7399 u16 16),Z2413,Z2413⟩,Z3292⟩,⟨⟨Z954,(R (R Z5304 u60 60) u124 124),Z954,Z954⟩,⟨(R u4 Z1836 4),Z6538,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,Z7516,Z2698,Z2698⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5581 u60 60) u124 124),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u103 Z2066 103),(R (R Z6945 u16 16) u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2896,Z7746,Z2896,Z2896⟩⟩,⟨⟨Z436,(R (R Z4357 u60 60) u124 124),Z436,Z436⟩,⟨Z1390,Z5856,Z1390,Z1390⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7218 u31 31),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z696 78),(R (R Z4697 u60 60) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z6309 u16 16),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z7431 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3351⟩,⟨⟨(R u4 Z986 4),Z5355,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z6614,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),Z7567,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R (R Z5409 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1946,(R Z6698 u64 64),Z1946,Z1946⟩,⟨Z2753,Z7644,Z2753,Z2753⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨Z1296,Z5698,Z1296,Z1296⟩,⟨Z2151,Z7048,Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R (R Z7793 u31 31) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4474 u106 106),Z546,Z546⟩,⟨(R Z1470 u31 31),Z5989,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2342,(R Z7286 u64 64),Z2342,Z2342⟩,Z3196⟩,⟨⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),Z6386,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,(R (R Z7459 u16 16) u31 31),Z2606,Z2606⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1154 u31 31),(R (R Z5478 u60 60) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1975,Z6826,Z1975,Z1975⟩,⟨(R u117 Z2787 117),(R Z7681 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4236,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1330,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1330,Z1330⟩,⟨Z2217,(R Z7109 u31 31),Z2217,Z2217⟩,⟨(R u121 Z2939 121),(R Z7829 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z6114,Z1499,Z1499⟩,⟨Z2382,(R Z7342 u64 64),Z2382,Z2382⟩,(R Z3237 u31 31)⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5274 u60 60) u106 106) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u103 Z1803 103),Z6478,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2661,(R (R Z7487 u16 16) u64 64),Z2661,Z2661⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1181,(R Z5547 u106 106),Z1181,Z1181⟩,⟨(R u103 Z2025 103),(R Z6902 u16 16),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2847 117),Z7719,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R Z5815 u60 60) u124 124),Z1372,Z1372⟩,⟨Z2237,(R Z7189 u16 16),Z2237,Z2237⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z684 78),(R (R Z4638 u60 60) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6218,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2438 103),(R Z7407 u16 16),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z964,Z5309,Z964,Z964⟩,⟨(R u68 Z1851 68),Z6553,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2713 u124 124),Z7526,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R (R Z5585 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6971,Z2083,Z2083⟩,⟨Z2900,Z7755,Z2900,Z2900⟩⟩,⟨⟨Z464,Z4368,Z464,Z464⟩,⟨Z1394,(R (R Z5861 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7237 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z700 78),Z4704,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1663 1),(R Z6322 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7438 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3357⟩,⟨⟨(R u68 Z999 68),(R Z5374 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6634,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z7586,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1087 22),(R (R Z5415 u60 60) u124 124),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1952,(R Z6763 u64 64),Z1952,Z1952⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7649,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3966,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1303,(R (R Z5705 u60 60) u124 124),Z1303,Z1303⟩,⟨Z2159,(R Z7070 u16 16),Z2159,Z2159⟩,⟨(R u57 Z2927 57),Z7806,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4496,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,Z6014,Z1475,Z1475⟩,⟨Z2347,(R Z7292 u64 64),Z2347,Z2347⟩,Z3200⟩,⟨⟨Z859,(R (R Z5219 u60 60) u124 124),Z859,Z859⟩,⟨Z1773,Z6409,Z1773,Z1773⟩,⟨Z2610,(R Z7471 u16 16),Z2610,Z2610⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1160,(R (R Z5496 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u103 Z2007 103),(R Z6847 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2810 53),(R Z7687 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4242 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1336,(R (R (R Z5787 u60 60) u106 106) u124 124),Z1336,Z1336⟩,⟨Z2222,Z7122,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7834,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4586 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1504 32),Z6130,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7361 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3246⟩,⟨⟨Z930,(R (R Z5282 u60 60) u124 124),Z930,Z930⟩,⟨Z1818,Z6494,Z1818,Z1818⟩,⟨Z2667,Z7501,Z2667,Z2667⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1191 32),Z5555,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2029 103),(R Z6935 u16 16),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2880 u64 64),Z7727,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4303 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R (R Z5829 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2241,(R (R Z7193 u16 16) u31 31),Z2241,Z2241⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z688 78),Z4648,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1597,Z6253,Z1597,Z1597⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7420 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3323⟩,⟨⟨Z969,Z5319,Z969,Z969⟩,⟨(R u68 Z1859 68),(R Z6565 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u124 124),(R (R Z7538 u31 31) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3866,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R Z5668 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),(R Z6991 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2904,(R Z7762 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z490 u106 106),Z4392,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1418 u60 60),Z5865,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2318,(R Z7256 u64 64),Z2318,Z2318⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z704 78),(R (R Z4712 u60 60) u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1700 65),(R Z6338 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7443 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3375⟩,⟨⟨(R u68 Z1008 68),(R Z5380 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z6654,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z7601 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z5391,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,Z6674,Z1931,Z1931⟩,⟨(R u117 Z2745 117),Z7633,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),Z5682,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z7021 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2909,(R Z7782 u31 31),Z2909,Z2909⟩⟩,⟨⟨Z529,(R (R Z4410 u60 60) u124 124),Z529,Z529⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5870 u60 60) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2325,Z7267,Z2325,Z2325⟩,Z3175⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),(R (R Z4723 u60 60) u124 124),(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨Z1729,Z6350,Z1729,Z1729⟩,⟨Z2582,(R Z7449 u16 16),Z2582,Z2582⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1099 22),Z5427,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1965,(R Z6787 u16 16),Z1965,Z1965⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z7657 u31 31),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4206,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1316,(R Z5760 u106 106),Z1316,Z1316⟩,⟨Z2198,(R Z7079 u16 16),Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R Z7814 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4510,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,Z6061,Z1485,Z1485⟩,⟨Z2353,(R Z7302 u16 16),Z2353,Z2353⟩,Z3208⟩,⟨⟨Z888,(R (R Z5255 u60 60) u124 124),Z888,Z888⟩,⟨(R Z1790 u39 39),Z6434,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2635,(R (R Z7478 u16 16) u64 64),Z2635,Z2635⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R (R Z5506 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2012 103),(R Z6873 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2834 117),Z7694,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,Z5795,Z1341,Z1341⟩,⟨Z2228,Z7134,Z2228,Z2228⟩,⟨(R u57 Z2952 57),(R Z7842 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z644,(R (R Z4609 u60 60) u124 124),Z644,Z644⟩,⟨(R u32 Z1513 32),(R Z6166 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 Z2407 48),Z7392,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3260⟩,⟨⟨Z942,Z5299,Z942,Z942⟩,⟨(R u4 Z1831 4),(R Z6530 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,(R Z7511 u64 64),Z2693,Z2693⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5564,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u103 Z2059 103),(R Z6942 u16 16),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2893,(R (R Z7740 u31 31) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z428 65),(R Z4332 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R (R Z5836 u60 60) u124 124),Z1387,Z1387⟩,⟨(R u48 Z2253 48),(R Z7200 u16 16),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z693 78),Z4688,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6298 u16 16),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7428 u16 16),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3337⟩,⟨⟨(R u4 Z980 4),(R (R Z5337 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z6602,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7561,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z5396,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,(R Z6686 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2750 117),Z7640,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3880,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),Z5686,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z7035 u64 64),Z2145,Z2145⟩,⟨(R u57 Z2916 57),(R Z7789 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z543,Z4417,Z543,Z543⟩,⟨Z1447,(R Z5970 u16 16),Z1447,Z1447⟩,⟨Z2334,(R Z7282 u64 64),Z2334,Z2334⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z6362,Z1744,Z1744⟩,⟨Z2601,(R (R Z7456 u16 16) u31 31),Z2601,Z2601⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1151 u31 31),(R (R (R Z5470 u60 60) u106 106) u124 124),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1972,Z6803,Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z7669,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨Z1326,(R Z5774 u106 106),Z1326,Z1326⟩,⟨Z2213,Z7089,Z2213,Z2213⟩,⟨(R u121 Z2936 121),Z7825,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4568 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R Z6098 u64 64),Z1496,Z1496⟩,⟨(R u48 Z2360 48),Z7309,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z911 u86 86),(R Z5269 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u103 Z1797 103),Z6453,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2649,(R Z7483 u16 16),Z2649,Z2649⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1177,Z5528,Z1177,Z1177⟩,⟨(R u103 Z2021 103),(R Z6882 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7704 u31 31) u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4278,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1367 u31 31),Z5812,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2234,(R Z7166 u64 64),Z2234,Z2234⟩,⟨(R u57 Z2956 57),(R Z7848 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4618,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1533,Z6206,Z1533,Z1533⟩,⟨(R u15 Z2414 15),(R Z7400 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z956,Z5305,Z956,Z956⟩,⟨(R u4 Z1837 4),Z6541,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R Z7521 u64 64),Z2699,Z2699⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1233 u96 96),Z5582,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2068,Z6948,Z2068,Z2068⟩,⟨Z2897,(R Z7747 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z440,(R (R Z4358 u60 60) u124 124),Z440,Z440⟩,⟨Z1391,(R (R Z5857 u60 60) u124 124),Z1391,Z1391⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7226 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z697 78),(R (R Z4698 u60 60) u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z6310 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R Z7433 u16 16) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3352⟩,⟨⟨(R u4 Z987 4),Z5359,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6618,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2731 53),Z7576,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5411,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,(R Z6710 u64 64),Z1949,Z1949⟩,⟨(R u53 Z2754 53),Z7646,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u22 Z238 22),Z3884,(R u22 Z238 22),(R u22 Z238 22)⟩,⟨Z1299,(R (R Z5699 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2154,(R Z7052 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2921 57),(R (R Z7795 u31 31) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4476 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u31 31),Z5990,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2344,Z7287,Z2344,Z2344⟩,Z3197⟩,⟨⟨(R u65 Z849 65),Z5207,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),Z6394,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,(R (R (R Z7460 u16 16) u31 31) u64 64),Z2607,Z2607⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1156,Z5479,Z1156,Z1156⟩,⟨Z1976,(R Z6828 u64 64),Z1976,Z1976⟩,⟨Z2806,Z7682,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4238,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1331,(R Z5784 u106 106),Z1331,Z1331⟩,⟨Z2219,(R Z7117 u64 64),Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R Z7831 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,(R (R (R Z4579 u60 60) u106 106) u124 124),Z599,Z599⟩,⟨Z1500,Z6118,Z1500,Z1500⟩,⟨(R u78 Z2383 78),Z7343,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3243⟩,⟨⟨(R Z916 u86 86),(R Z5275 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1805,(R Z6490 u64 64),Z1805,Z1805⟩,⟨Z2662,(R (R Z7488 u16 16) u64 64),Z2662,Z2662⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,(R (R (R Z5548 u60 60) u106 106) u124 124),Z1182,Z1182⟩,⟨(R u103 Z2026 103),(R Z6916 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7722 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4300,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z5816,Z1373,Z1373⟩,⟨Z2238,(R Z7190 u16 16),Z2238,Z2238⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u78 Z685 78),(R (R Z4640 u60 60) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1590,Z6222,Z1590,Z1590⟩,⟨Z2439,(R Z7408 u16 16),Z2439,Z2439⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z966,(R (R Z5310 u60 60) u124 124),Z966,Z966⟩,⟨(R u68 Z1853 68),Z6554,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2714 u124 124),Z7527,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3841,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),Z5586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z6973 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2901,(R Z7758 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R Z466 u14 14),Z4374,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1395 32),Z5862,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7238,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z701 78),(R (R Z4709 u60 60) u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1689 65),(R Z6326 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7439 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3359⟩,⟨⟨(R u68 Z1002 68),(R Z5376 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6638,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7587 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1088 22),(R (R Z5416 u60 60) u124 124),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1954,(R Z6764 u16 16),Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z7651 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4190,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1305,(R (R Z5706 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2161,(R Z7071 u16 16),Z2161,Z2161⟩,⟨(R u57 Z2928 57),(R Z7807 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4500,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z6026 u64 64),Z1476,Z1476⟩,⟨Z2348,(R Z7293 u16 16),Z2348,Z2348⟩,Z3203⟩,⟨⟨Z864,Z5231,Z864,Z864⟩,⟨Z1779,Z6418,Z1779,Z1779⟩,⟨Z2611,(R (R Z7473 u16 16) u64 64),Z2611,Z2611⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R (R Z5500 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u103 Z2008 103),(R (R Z6855 u31 31) u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2817 53),(R Z7688 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4243 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,(R Z5788 u106 106),Z1337,Z1337⟩,⟨Z2223,Z7123,Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z7835,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4592,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u22 Z1505 22),Z6138,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2401,(R Z7365 u31 31),Z2401,Z2401⟩,Z3247⟩,⟨⟨Z935,Z5283,Z935,Z935⟩,⟨(R u4 Z1822 4),Z6502,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,Z7502,Z2673,Z2673⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R (R Z5556 u60 60) u124 124),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2030,(R Z6936 u16 16),Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R Z7729 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4304 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R (R Z5832 u60 60) u124 124),Z1379,Z1379⟩,⟨Z2242,(R Z7194 u16 16),Z2242,Z2242⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z689 78),Z4676,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6258 u31 31),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u48 Z2455 48),(R Z7423 u16 16),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3325⟩,⟨⟨Z970,(R (R Z5324 u60 60) u124 124),Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z6566 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u124 124),Z7542,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3868,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2095 57),(R Z7000 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2905,Z7763,Z2905,Z2905⟩⟩,⟨⟨(R u15 Z500 15),Z4404,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1422,(R (R Z5866 u60 60) u124 124),Z1422,Z1422⟩,⟨Z2319,(R Z7260 u31 31),Z2319,Z2319⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z716 15),Z4716,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),(R Z6340 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7444 u16 16) u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3376⟩,⟨⟨(R u68 Z1010 68),(R Z5381 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6658,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R (R Z7604 u31 31) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨Z1933,Z6678,Z1933,Z1933⟩,⟨(R u117 Z2747 117),(R Z7634 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1274 121),Z5683,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z7023,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2910,(R (R Z7786 u31 31) u64 64),Z2910,Z2910⟩⟩,⟨⟨Z535,(R (R Z4411 u60 60) u124 124),Z535,Z535⟩,⟨(R Z1444 u124 124),Z5871,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2328,Z7274,Z2328,Z2328⟩,Z3177⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),(R (R Z4724 u60 60) u124 124),(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨Z1734,Z6354,Z1734,Z1734⟩,⟨Z2585,(R Z7450 u16 16),Z2585,Z2585⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1100 22),(R (R Z5428 u60 60) u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1966,(R Z6789 u16 16),Z1966,Z1966⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7659 u31 31) u64 64),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4214 u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1317,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1317,Z1317⟩,⟨Z2207,(R (R Z7081 u16 16) u64 64),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R Z7817 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4556 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,Z6070,Z1487,Z1487⟩,⟨Z2354,(R Z7303 u16 16),Z2354,Z2354⟩,Z3209⟩,⟨⟨Z892,Z5256,Z892,Z892⟩,⟨(R Z1791 u39 39),Z6442,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2639,(R Z7479 u16 16),Z2639,Z2639⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1169,(R (R Z5507 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u103 Z2013 103),(R Z6877 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7696 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4268,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R (R Z5804 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2230,(R Z7136 u64 64),Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z7843,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z645,(R (R Z4610 u60 60) u124 124),Z645,Z645⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z6174 u16 16),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u48 (R u15 Z2408 15) 48),(R Z7394 u64 64),(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,Z3261⟩,⟨⟨Z950,(R (R Z5300 u60 60) u124 124),Z950,Z950⟩,⟨(R u4 Z1833 4),(R Z6533 u31 31),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2695,Z7512,Z2695,Z2695⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5574 u60 60) u124 124),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u103 Z2060 103),(R Z6943 u16 16),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2894,Z7744,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5837,Z1388,Z1388⟩,⟨(R u48 Z2255 48),(R (R Z7201 u16 16) u64 64),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z694 78),Z4690,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1617 32),(R Z6302 u16 16),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u48 (R Z2476 u16 16) 48),(R Z7429 u16 16),(R u48 (R Z2476 u16 16) 48),(R u48 (R Z2476 u16 16) 48)⟩,Z3339⟩,⟨⟨(R u4 Z982 4),Z5338,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z6606,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R Z7563 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5405 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z6690,Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z7641,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),Z5694,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,(R Z7036 u64 64),Z2147,Z2147⟩,⟨(R u57 Z2917 57),(R (R Z7790 u31 31) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4418,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1453,Z5974,Z1453,Z1453⟩,⟨Z2336,Z7283,Z2336,Z2336⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z840 65),(R Z5198 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),Z6370,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,(R (R Z7457 u16 16) u31 31),Z2602,Z2602⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1152,(R Z5471 u106 106),Z1152,Z1152⟩,⟨Z1973,(R Z6805 u64 64),Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R Z7672 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4224,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1328,Z1328⟩,⟨Z2215,Z7107,Z2215,Z2215⟩,⟨(R u121 Z2937 121),(R Z7826 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4572 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,(R Z6100 u64 64),Z1497,Z1497⟩,⟨(R u48 Z2362 48),Z7332,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R Z913 u86 86),(R Z5271 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1799,Z6454,Z1799,Z1799⟩,⟨Z2659,(R (R Z7485 u16 16) u64 64),Z2659,Z2659⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3792,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1178,(R (R Z5529 u60 60) u124 124),Z1178,Z1178⟩,⟨(R u103 Z2023 103),(R Z6886 u16 16),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2845 117),Z7707,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,Z4282,Z387,Z387⟩,⟨Z1368,Z5813,Z1368,Z1368⟩,⟨Z2235,(R Z7169 u64 64),Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R Z7850 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4632,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),Z6213,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2417 15),(R Z7401 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z958,(R (R Z5307 u60 60) u124 124),Z958,Z958⟩,⟨(R u4 Z1838 4),Z6545,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,Z7523,Z2704,Z2704⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5583,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2072,(R Z6958 u64 64),Z2072,Z2072⟩,⟨Z2898,(R Z7753 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4359 u60 60) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1392,Z5859,Z1392,Z1392⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7227,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z698 78),(R (R Z4699 u60 60) u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z6314 u16 16) u31 31),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7434 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩,⟨⟨(R u4 Z989 4),(R (R Z5360 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z6622,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R Z7577 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R (R Z5412 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,(R Z6733 u16 16),Z1950,Z1950⟩,⟨(R u53 Z2755 53),Z7647,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1300,(R (R Z5702 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2156,(R Z7053 u16 16),Z2156,Z2156⟩,⟨(R u57 Z2922 57),(R Z7802 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4480,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R Z5994 u31 31),Z1472,Z1472⟩,⟨Z2345,(R Z7289 u64 64),Z2345,Z2345⟩,Z3198⟩,⟨⟨(R u65 Z851 65),(R Z5212 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),(R Z6398 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,(R Z7465 u16 16),Z2608,Z2608⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1157,(R (R Z5485 u60 60) u124 124),Z1157,Z1157⟩,⟨(R u103 Z2004 103),Z6831,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2807 53),(R Z7684 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4240,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1334,(R Z5785 u106 106),Z1334,Z1334⟩,⟨Z2220,(R Z7119 u31 31),Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7832 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1501 32),Z6126,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u78 Z2384 78),Z7349,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3244⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨(R u103 Z1808 103),(R Z6492 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2665,Z7490,Z2665,Z2665⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3800,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5549 u106 106),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u103 Z2027 103),(R Z6917 u16 16),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2859,Z7723,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4301 u60 60) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1374,(R (R Z5825 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2239,(R Z7191 u16 16),Z2239,Z2239⟩,Z2999⟩,⟨⟨(R u78 Z686 78),Z4644,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1592,(R Z6230 u64 64),Z1592,Z1592⟩,⟨(R u103 Z2441 103),(R (R Z7410 u16 16) u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3317⟩,⟨⟨Z967,(R (R Z5311 u60 60) u124 124),Z967,Z967⟩,⟨(R u68 Z1854 68),Z6557,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z7528,Z2715,Z2715⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),(R Z5664 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z6981 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2902,Z7759,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z472 78),Z4376,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1399 32),(R (R Z5863 u60 60) u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,Z7244,Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z702 78),(R (R Z4710 u60 60) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1692 65),(R Z6330 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7440 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3372⟩,⟨⟨(R u68 Z1004 68),(R Z5378 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6642,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2738 117),Z7595,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1090 22),Z5417,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1961,(R Z6781 u16 16),Z1961,Z1961⟩,⟨(R u53 Z2759 53),(R Z7654 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z4192,Z281,Z281⟩,⟨Z1310,(R Z5753 u106 106),Z1310,Z1310⟩,⟨Z2189,(R Z7072 u16 16),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z7810,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4502 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1478,Z6030,Z1478,Z1478⟩,⟨(R u48 Z2349 48),(R Z7296 u16 16),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3205⟩,⟨⟨(R u22 Z871 22),(R (R Z5232 u60 60) u124 124),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R Z1787 u39 39),Z6422,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2613,(R Z7474 u16 16),Z2613,Z2613⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,Z5501,Z1163,Z1163⟩,⟨(R u103 Z2009 103),Z6859,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2819 53),Z7691,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4248,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,Z5792,Z1338,Z1338⟩,⟨Z2224,Z7124,Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z7836 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4600,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1507,Z6146,Z1507,Z1507⟩,⟨(R u48 Z2402 48),(R (R Z7369 u31 31) u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3256⟩,⟨⟨Z938,Z5288,Z938,Z938⟩,⟨(R u4 Z1825 4),Z6514,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,(R Z7503 u31 31),Z2689,Z2689⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5557,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u48 Z2044 48),(R (R Z6937 u16 16) u31 31),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2883 u64 64),(R Z7731 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5833,Z1381,Z1381⟩,⟨(R u48 Z2243 48),(R Z7197 u16 16),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z690 78),(R (R Z4682 u60 60) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1601 u96 96),Z6262,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u48 Z2456 48),(R Z7424 u16 16),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3331⟩,⟨⟨(R u4 Z973 4),(R Z5330 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z6568 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R Z7551 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3873,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1265 121),(R Z5670 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z7004 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2906,(R Z7765 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z506 15),Z4406,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1423,(R (R Z5867 u60 60) u124 124),Z1423,Z1423⟩,⟨Z2320,(R Z7261 u31 31),Z2320,Z2320⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z718 15),Z4718,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1706,(R Z6342 u16 16),Z1706,Z1706⟩,⟨Z2560,(R Z7445 u16 16),Z2560,Z2560⟩,Z3380⟩,⟨⟨(R u68 Z1012 68),(R (R Z5387 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z7611 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z5394 u60 60) u124 124),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1935,Z6682,Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z7635,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),(R (R Z5684 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),(R Z7030 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2911,(R Z7787 u31 31),Z2911,Z2911⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4412 u60 60) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5872 u60 60) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2330,(R Z7277 u64 64),Z2330,Z2330⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u31 31),(R (R Z4726 u60 60) u124 124),(R (R (R u15 Z730 15) u16 16) u31 31),(R (R (R u15 Z730 15) u16 16) u31 31)⟩,⟨Z1735,Z6358,Z1735,Z1735⟩,⟨Z2598,(R (R Z7452 u16 16) u64 64),Z2598,Z2598⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,Z5446,Z1129,Z1129⟩,⟨Z1968,(R Z6790 u16 16),Z1968,Z1968⟩,⟨(R u117 Z2780 117),Z7663,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4216 u106 106),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1322,(R Z5766 u106 106),Z1322,Z1322⟩,⟨Z2210,Z7083,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z7819,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4560 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1490,Z6082,Z1490,Z1490⟩,⟨Z2356,(R Z7304 u16 16),Z2356,Z2356⟩,Z3211⟩,⟨⟨Z899,Z5257,Z899,Z899⟩,⟨(R u103 Z1792 103),(R Z6446 u64 64),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2647,(R Z7480 u16 16),Z2647,Z2647⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,Z5508,Z1172,Z1172⟩,⟨(R u103 Z2014 103),Z6878,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2836 117),(R Z7700 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4275 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1363 u31 31),(R (R Z5808 u60 60) u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2232,(R (R Z7144 u31 31) u64 64),Z2232,Z2232⟩,⟨(R u57 Z2954 57),(R Z7845 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4612 u60 60) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u22 Z1518 22),Z6193,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u48 (R u15 Z2411 15) 48),(R Z7396 u64 64),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,Z3263⟩,⟨⟨Z952,Z5303,Z952,Z952⟩,⟨(R u4 Z1834 4),Z6537,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,Z7514,Z2696,Z2696⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3831,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u86 86),(R (R Z5578 u60 60) u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u103 Z2062 103),(R Z6944 u16 16),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2895,Z7745,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),Z4354,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R Z5854 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2266 u60 60),Z7204,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z695 78),Z4696,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z6306 u16 16),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z7430 u16 16),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3341⟩,⟨⟨(R u4 Z984 4),Z5339,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6610,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),(R Z7566 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),Z5407,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z6694,Z1945,Z1945⟩,⟨(R u117 Z2752 117),(R Z7642 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z3882,Z225,Z225⟩,⟨Z1288,(R (R Z5695 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2149,(R Z7038 u16 16),Z2149,Z2149⟩,⟨(R u57 Z2918 57),(R Z7791 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4419,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1469 u31 31),Z5982,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2339,Z7284,Z2339,Z2339⟩,Z3183⟩,⟨⟨(R u65 Z843 65),(R (R Z5205 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z6382,Z1761,Z1761⟩,⟨Z2605,(R (R Z7458 u16 16) u31 31),Z2605,Z2605⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1153 u31 31),Z5473,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1974,Z6821,Z1974,Z1974⟩,⟨(R u117 Z2785 117),(R Z7677 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4234,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1329,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1329,Z1329⟩,⟨Z2216,Z7108,Z2216,Z2216⟩,⟨(R u121 Z2938 121),Z7827,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4576 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,(R Z6110 u16 16),Z1498,Z1498⟩,⟨Z2365,(R Z7334 u31 31),Z2365,Z2365⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z914,(R Z5273 u106 106),Z914,Z914⟩,⟨(R u103 Z1802 103),Z6462,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2660,(R Z7486 u16 16),Z2660,Z2660⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3793,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1179,(R Z5543 u106 106),Z1179,Z1179⟩,⟨(R u103 Z2024 103),(R Z6900 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7708,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4284,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R (R Z5814 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2236,(R Z7173 u16 16),Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R Z7852 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4636,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1545 78),Z6214,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u15 Z2420 15),(R Z7406 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z961,Z5308,Z961,Z961⟩,⟨(R u68 Z1848 68),Z6549,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,Z7525,Z2705,Z2705⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R (R Z5584 u60 60) u124 124),Z1235,Z1235⟩,⟨(R Z2082 u112 112),(R Z6970 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2899,Z7754,Z2899,Z2899⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4360 u60 60) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1393,(R (R Z5860 u60 60) u124 124),Z1393,Z1393⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7229 u31 31),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u78 Z699 78),(R (R Z4700 u60 60) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,(R Z6318 u16 16),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7435 u16 16) u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩,⟨⟨(R u4 Z990 4),Z5362,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),(R Z6626 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z7580,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),Z5414,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1951,(R Z6749 u16 16),Z1951,Z1951⟩,⟨(R u53 Z2756 53),Z7648,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,Z5704,Z1302,Z1302⟩,⟨Z2157,(R Z7068 u16 16),Z2157,Z2157⟩,⟨(R u57 Z2926 57),Z7803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4484,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1473 u31 31),Z5998,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2346,(R Z7291 u64 64),Z2346,Z2346⟩,Z3199⟩,⟨⟨(R u65 Z854 65),Z5218,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨Z2609,(R (R Z7467 u16 16) u64 64),Z2609,Z2609⟩,Z3460⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z1158,Z5486,Z1158,Z1158⟩,⟨(R u103 Z2005 103),Z6845,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2808 53),(R Z7686 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4241 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1335,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1335,Z1335⟩,⟨Z2221,Z7120,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7833,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4584 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6129,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u78 Z2394 78),(R Z7352 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3245⟩,⟨⟨Z924,Z5281,Z924,Z924⟩,⟨Z1815,Z6493,Z1815,Z1815⟩,⟨Z2666,(R Z7500 u64 64),Z2666,Z2666⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u22 Z1186 22),(R Z5550 u106 106),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u103 Z2028 103),(R Z6934 u16 16),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2878,(R Z7726 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4302 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5827,Z1375,Z1375⟩,⟨Z2240,(R Z7192 u16 16),Z2240,Z2240⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z687 78),Z4646,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1594,(R Z6234 u16 16),Z1594,Z1594⟩,⟨(R u103 Z2444 103),(R Z7413 u16 16),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3319⟩,⟨⟨Z968,Z5312,Z968,Z968⟩,⟨(R u68 Z1857 68),Z6561,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u124 124),(R Z7530 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3861,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1245 57),(R Z5666 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2091 57),Z6982,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2903,Z7760,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z478 78),(R Z4384 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1405 32),Z5864,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2316,(R Z7247 u64 64),Z2316,Z2316⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z703 78),(R (R Z4711 u60 60) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1694 65),(R Z6334 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7441 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3373⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6650 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2739 117),(R Z7596 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1093 22),(R Z5421 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1962,(R Z6783 u16 16),Z1962,Z1962⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z7655 u31 31),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4196,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1311,(R Z5757 u106 106),Z1311,Z1311⟩,⟨Z2194,(R Z7076 u16 16),Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R Z7811 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4504 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R Z6042 u16 16),Z1481,Z1481⟩,⟨(R u48 Z2350 48),(R (R Z7298 u16 16) u31 31),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3206⟩,⟨⟨Z879,Z5250,Z879,Z879⟩,⟨(R Z1788 u39 39),Z6426,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2623,(R Z7475 u16 16),Z2623,Z2623⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1164,(R (R Z5503 u60 60) u124 124),Z1164,Z1164⟩,⟨(R u103 Z2010 103),(R Z6862 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2821 53),Z7692,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4250,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1339,(R (R Z5793 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2225,Z7131,Z2225,Z2225⟩,⟨Z2946,(R Z7839 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z634 78),Z4604,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u22 Z1509 22),Z6150,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u48 Z2404 48),(R Z7387 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3258⟩,⟨⟨Z940,(R (R Z5289 u60 60) u124 124),Z940,Z940⟩,⟨(R u4 Z1827 4),Z6518,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2690 u60 60),Z7504,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1215,Z5558,Z1215,Z1215⟩,⟨(R u48 Z2045 48),(R Z6938 u16 16),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2885 u64 64),(R Z7733 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5834,Z1384,Z1384⟩,⟨(R u48 Z2247 48),(R Z7198 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z691 78),(R (R Z4683 u60 60) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6278,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u48 Z2459 48),(R (R Z7425 u16 16) u31 31),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3333⟩,⟨⟨(R u4 Z976 4),Z5331,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z6570 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z7557,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3874,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),(R (R Z5677 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R (R Z7008 u31 31) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,(R Z7767 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u15 Z512 15),Z4408,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1441 u96 96),Z5868,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,(R Z7262 u31 31),Z2321,Z2321⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z720 15),(R (R Z4721 u60 60) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1712,(R (R Z6346 u16 16) u64 64),Z1712,Z1712⟩,⟨Z2576,(R Z7447 u16 16),Z2576,Z2576⟩,Z3382⟩,⟨⟨(R u68 Z1013 68),Z5388,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,(R Z6670 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z7619,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34192 ok34192)
