import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s34647 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178841) (lf 8117288053041151606810) (lf 286725)) (node (lf 7046766631) (lf 1080981565829988357) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 9150611983537613340730) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150634525732254580904) (lf 6936669403027247153164) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624254603) (lf 126452897726469) (lf 8560181053094384680996) (lf 13624254603)) (node (lf 16174686353) (lf 1008908577555300398) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1144040757645852750) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 7010456380421731205134) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838921751) (lf 1116991672695062580) (lf 7674737351848366751806) (lf 5838921751)) (node (lf 16711622825) (lf 918833285667848244) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570696) (lf 1022418279878557708) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496542763149099064) (lf 5682272796012252938260) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375612439) (lf 112155823800327) (lf 6375612439) (lf 6375612439)) (node (lf 1613893) (lf 139646433083446) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 1022420480646676518) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 7305604289999667413014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3359079) (lf 855768597904474138) (lf 1335443)) (node (lf 15637881001) (lf 1035953265466703877) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 963882476215369804) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 8117315066942334484492) (lf 1941675) (lf 1941675))) (node (node (lf 79174434898054) (lf 9060335662) (lf 104464745218086) (lf 79174434898054)) (node (lf 33538930286613) (lf 125351037091886) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 1080989262411497556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 7674584203072756809742) (lf 2007251) (lf 2007251))) (node (node (lf 5972959257) (lf 117656670355510) (lf 7969930296323065118788) (lf 5972959257)) (node (lf 855787295844221082) (lf 1035926877187506228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321749) (lf 1022407285298987028) (lf 6510321749) (lf 6510321749)) (node (lf 208914994659388) (lf 84672327663636) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10551960982613844508686) (lf 117653516173317) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1630279) (lf 1117015860944044086) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 15235252284) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 6789140491931134230550) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3391859) (lf 792721501656055840) (lf 1171591)) (node (lf 15906250917) (lf 1144040757645852679) (lf 15906250917) (lf 15906250917)) (node (lf 100949364644900102929465358) (lf 8855464088253328293964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 8560181039900245147660) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 136347495284741) (lf 120958090969136) (lf 10805715087)) (node (lf 134702322458773) (lf 1080987063388209198) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 9371972927815693402198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958517) (lf 8560117990604973473806) (lf 958517) (lf 958517))) (node (node (lf 12550627467) (lf 918836583665713157) (lf 13288325190) (lf 12550627467)) (node (lf 4228341807) (lf 9371972909123995729972) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 1022435872735952918) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 91269397528596) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 139646903238734) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 8412634134196832010298) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 15235481688) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 7305757412386998288406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646727) (lf 3473789) (lf 891800693458386976) (lf 1646727)) (node (lf 34637770711055) (lf 1116991671687872558) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901283135817486237712) (lf 1008923970718318670) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 666610816484802574) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 98964972666932) (lf 7674701321951836094524) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1008905279020384308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 8855473108646722584676) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 7674728318260832927758) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241394701) (lf 1026922978548154426) (lf 6241394701) (lf 6241394701)) (node (lf 12685090977) (lf 1144016568389681206) (lf 12685090977) (lf 12685090977)) (node (lf 12986944727638820388896) (lf 1022420480244023328) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162391) (lf 882786897133862932) (lf 3162391) (lf 3162391))) (node (node (lf 56628003282983) (lf 136347495596037) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335817) (lf 1035930175722389562) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659625) (lf 5903624713299868942348) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457359) (lf 8560181045397803286550) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 91269800181786) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1117010364392734806) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 9371981919621785370682) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 693631314737446924) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 98964972404782) (lf 6789194543922755797030) (lf 11476885643)) (node (lf 3959873587) (lf 1116994970222805038) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 1008923970718318676) (lf 1761491) (lf 1761491)) (node (lf 958563) (lf 693632414249074702) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 102258474139653) (lf 8117504245614475083838) (lf 963853893275631750)) (node (lf 34638710399003) (lf 9150503893848021368884) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 124803965763596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 7010438369321756573716) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1812127759) (lf 1026932874152804428) (lf 1812127759) (lf 1812127759)) (node (lf 97926090784102505085681668) (lf 131948912214070) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408175) (lf 8559982887014198624278) (lf 3408175) (lf 3408175)))) (node (node (node (lf 106501) (lf 3539303) (lf 936833391197290522) (lf 106501)) (node (lf 3959775267) (lf 1117018060839911524) (lf 3959775267) (lf 3959775267)) (node (lf 8707800064226900869260) (lf 1080976068271833164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 828739303558807564) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 117653515911173) (lf 120957419880486) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 139646433083438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1117019159478976596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 7010510423617259749390) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 126450682740741) (lf 8560262135479863541828) (lf 12416393367)) (node (lf 4094124085) (lf 8265105214304626065460) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 1022420479438716948) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 7674566191972782178324) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 125353251864654) (lf 270361) (lf 270361)) (node (lf 98531217821732469624815622) (lf 1117018059967332406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473719) (lf 7010510428015306260502) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204807) (lf 3252619) (lf 8117414157129253093408) (lf 204807)) (node (lf 15906152589) (lf 1144046255204073477) (lf 15906152589) (lf 15906152589)) (node (lf 44535523156041) (lf 9150621000632472748108) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941709) (lf 990868890144440332) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 139647037456430) (lf 103366441533496) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1080989262411497518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9372026971011221946454) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 846754801579950094) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093911067) (lf 102263507501114) (lf 118761215164496) (lf 4093911067)) (node (lf 69823216672815) (lf 9150666023434607001652) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051105) (lf 15234940950) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 7674674278363839266836) (lf 3383707) (lf 3383707))) (node (node (lf 55528894275619) (lf 123151745449991) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 9371864826031473524794) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 1859678) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 103364159832086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 3383707) (lf 114359947362336) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 5234933806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 1117010363385823310) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 6124994650483552600078) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1008905281637974068) (lf 107764756545596) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1116991671687888948) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 9372026978707803340900) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 891790797853736974) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241624085) (lf 1080966174076698682) (lf 6241624085) (lf 6241624085)) (node (lf 104466222612656) (lf 1008918473160097846) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709622460577) (lf 1022435873407041568) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 108861583835156) (lf 3375389) (lf 3375389))) (node (node (lf 88858040197222780681601030) (lf 139646433132549) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 8265105217603160948794) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 7231790286609372577804) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342673) (lf 114359276273686) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 828747000140202010) (lf 1597573)) (node (lf 11879653543) (lf 1026943867054456839) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 112155823816780) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 7010483400919983849484) (lf 909387) (lf 909387))) (node (node (lf 5167489035) (lf 102258474074117) (lf 6936804525309719674918) (lf 5167489035)) (node (lf 12550840499) (lf 963882476215304238) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 1117010363385823316) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 6936696425724523053070) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 112159112134710) (lf 118760007204926) (lf 1677910037)) (node (lf 11584825526706189451290) (lf 1008905279020580916) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14765670602) (lf 1022399588314824718) (lf 14765670602) (lf 14765670602)) (node (lf 1121531563521933528) (lf 675621314274443284) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6375563279) (lf 1080976069681348684) (lf 6375563279) (lf 6375563279)) (node (lf 125907571876035) (lf 1026938369496236086) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644037) (lf 15235153968) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522863) (lf 6936696430122569564182) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1155205) (lf 3539307) (lf 990876586725834778) (lf 1155205)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139655) (lf 8486466156383682871372) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 103363488743436) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 125351036829701) (lf 101166881374256) (lf 5435957263)) (node (lf 101716973740197) (lf 131948912214062) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1144050653250650196) (lf 52232775721031) (lf 52232775721031)) (node (lf 1108019663920054450) (lf 8560036925811680657422) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563877013) (lf 131948911968263) (lf 127556503011396) (lf 14563877013)) (node (lf 12685107381) (lf 8412724202890844700724) (lf 12685107381) (lf 12685107381)) (node (lf 15034196172) (lf 1022438071625023508) (lf 15034196172) (lf 15034196172)) (node (lf 1720444884026638398) (lf 7010501419716539875348) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15100813465) (lf 126452897726542) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1144040757645852726) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1022435876628267088) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 7010555464011580047382) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335877) (lf 3449251) (lf 855771896439357472) (lf 335877)) (node (lf 1062946280492531852) (lf 1144050653250650117) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843434569) (lf 9372062994310682837068) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 127552744914956) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 104465953177656) (lf 14027202705)) (node (lf 31339772796951) (lf 1144040757645852718) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068102) (lf 9150612004428334268512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023543) (lf 7305766415188206534670) (lf 2023543) (lf 2023543))) (node (node (lf 6241345557) (lf 963872580610506757) (lf 127557308317776) (lf 6241345557)) (node (lf 17047216314) (lf 102259816349750) (lf 17047216314) (lf 17047216314)) (node (lf 53332555800657) (lf 1022425977399590938) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 8117414150532183326740) (lf 3260681) (lf 3260681))) (node (node (lf 12148056227) (lf 125351037140999) (lf 12148056227) (lf 12148056227)) (node (lf 7047159881) (lf 1026922976333381690) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 5903597691702104670220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260743) (lf 855766398881218582) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384601) (lf 3506559) (lf 120957017227296) (lf 1384601)) (node (lf 1369121227842846736) (lf 125351036895278) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 132506252353737) (lf 1117015860944044110) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 7231799294908138962958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 1035926877187244037) (lf 114361826410556) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 837768492375031860) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 9372063008604333998182) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 114358739402766) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020239933452) (lf 1116994970222804999) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 103366442483872) (lf 1117004865827602486) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709823778976) (lf 15235022880) (lf 123709823778976) (lf 123709823778976)) (node (lf 3359007) (lf 118757188632596) (lf 3359007) (lf 3359007))) (node (node (lf 1035920284480454790) (lf 1008923970718318597) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679563) (lf 9371909862027747311674) (lf 1679563) (lf 1679563)) (node (lf 132506789388457) (lf 81373255860236) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473749) (lf 120956346138646) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 103364428267546) (lf 1597575)) (node (lf 12416524453) (lf 1117015860944044039) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 1035940071326990412) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164704931299370) (lf 87970325725196) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13758505101) (lf 112159112134702) (lf 7010609516003201613862) (lf 13758505101)) (node (lf 12550824083) (lf 1117004865827602478) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 1080987063388209236) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 7969714093854136991758) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 5637586949) (lf 127556100358206) (lf 2214797333)) (node (lf 105015911276715) (lf 1144013269854961716) (lf 105015911276715) (lf 105015911276715)) (node (lf 14094516378) (lf 15234875406) (lf 14094516378) (lf 14094516378)) (node (lf 1121531562716496056) (lf 7305604288900155785236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375858199) (lf 1144026463994478599) (lf 6375858199) (lf 6375858199)) (node (lf 8412634141899923931268) (lf 1144031961552699446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 1022425979681292348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 7969714098252183502870) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3441009) (lf 7674584212968361459744) (lf 122887)) (node (lf 11476967565) (lf 1117019159478976517) (lf 11476967565) (lf 11476967565)) (node (lf 52232104534087) (lf 8412724216084984234060) (lf 52232104534087) (lf 52232104534087)) (node (lf 893029) (lf 8117450174931155845132) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 131948911902725) (lf 107763951239216) (lf 3288604689)) (node (lf 134702859493557) (lf 1080981565829988398) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 9371954913417183887446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131093) (lf 96766553096206) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 139646432886789) (lf 972886377472131142) (lf 1269787)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 1022405086409916438) (lf 6510338127) (lf 6510338127)) (node (lf 17114775742) (lf 8117306064141126238228) (lf 17114775742) (lf 17114775742))) (node (node (lf 2617548835) (lf 136347495546885) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789254) (lf 918836583800078394) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805189808295) (lf 990910671921840216) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 7674674279463350894614) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1106053) (lf 3375485) (lf 882793494203629600) (lf 1106053)) (node (lf 26941189349415) (lf 837768490630152238) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 126450682986574) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 6124985643284297842702) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 98961281417221) (lf 990893079400251448) (lf 10403094675)) (node (lf 34638307680295) (lf 837768490630168628) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004270018969750) (lf 9371981940512506298464) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147447) (lf 855762000834707470) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214764557) (lf 1008908580038639674) (lf 14764720220) (lf 2214764557)) (node (lf 12819308721) (lf 1026922976333217846) (lf 12819308721) (lf 12819308721)) (node (lf 12986944728738600517712) (lf 124804905287706) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 8117423157731438084116) (lf 3195157) (lf 3195157))) (node (node (lf 15369314469) (lf 126452897726548) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 1144016568389845050) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 7674485122781442850828) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457357) (lf 882787996645490710) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1138699) (lf 9060335621) (lf 7010591500505180471332) (lf 1138699)) (node (lf 1450129) (lf 918836583665713198) (lf 1450129) (lf 1450129)) (node (lf 1080978823225868432) (lf 1117018059967332430) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132506789224625) (lf 8117243010447808053262) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 98966046916740) (lf 1080962874132037639) (lf 120958896275516) (lf 98966046916740)) (node (lf 11511308765289616048152) (lf 8855274923874838855732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1022401787203895308) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 8560280120191559106574) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128795) (lf 112155421147141) (lf 4228128795) (lf 4228128795)) (node (lf 14161584323) (lf 123151745400886) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1022425978070679588) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 127553281785876) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 1026938369496236039) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9150593969139103825978) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 8117243009348296425484) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424599) (lf 7010483408616565243930) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 720660609083113498) (lf 548869)) (node (lf 3288670245) (lf 1080981567239487574) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 9371972912422530613306) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579047833768) (lf 7305604284502109274124) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403045515) (lf 131950455947269) (lf 120957285662756) (lf 10403045515)) (node (lf 1466419) (lf 1026922976333217838) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1117024657037197390) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 7231817309306648477710) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546404981246148614) (lf 1144013269854748677) (lf 8117459209618201296958) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 7896125296833490157620) (lf 16711622809) (lf 16711622809)) (node (lf 1008925627905540248) (lf 1022420478901846028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456473) (lf 5903633724897170210836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228128783) (lf 112159246417996) (lf 4228128783) (lf 4228128783)) (node (lf 55530505183301) (lf 117653516222518) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1022421580158320678) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 7969687076654419230742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3408231) (lf 8560145018799807512602) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1035953267547095140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 1008918473160163404) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 7674638245168773726220) (lf 1958115) (lf 1958115))) (node (node (lf 79174434898054) (lf 5637521413) (lf 108862791794726) (lf 79174434898054)) (node (lf 31339638464533) (lf 126450682937390) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 1117018059967332436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007219) (lf 8560027918612425900046) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 123154228576310) (lf 936856480941473860) (lf 5973155865)) (node (lf 855787295844155546) (lf 1080962874132299828) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321741) (lf 1022408384810631188) (lf 6510321741) (lf 6510321741)) (node (lf 208914457788476) (lf 6789122476433113088020) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10551960982613844475918) (lf 117656804573262) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 56630151028807) (lf 1144037459110920246) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 15235268670) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 6936714444521079078934) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3424627) (lf 96767761055776) (lf 1237127)) (node (lf 12685025421) (lf 1144040758250029158) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929432590) (lf 9150611993433217990732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974509) (lf 108861046964236) (lf 1974509) (lf 1974509))) (node (node (lf 11879456911) (lf 136348368306222) (lf 11811930160) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1117015860944044078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 8855473100950141190230) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 101164599672846) (lf 7852564565) (lf 7852564565))) (node (node (lf 102264984453258) (lf 918836587491065914) (lf 127556637229126) (lf 102264984453258)) (node (lf 69823216705583) (lf 8855473082258443518004) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604047) (lf 1022438071759241238) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 7674638249566820237332) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 139647037456462) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 8486421110491804434490) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1044959922884509788) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 7969840199041750106134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3506557) (lf 8560181050895361425440) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1144013269854748718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 1026938369496236110) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 8559955861018387841038) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 98961684070407) (lf 855787289602146364) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1026919677798301748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 9150621013826612281444) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 882783598598979598) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241624097) (lf 1035930177802911802) (lf 6241624097) (lf 6241624097)) (node (lf 12685025441) (lf 112155421147190) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961617) (lf 1022424878290599968) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 107762072190996) (lf 3211543) (lf 3211543))) (node (node (lf 56628540153895) (lf 136348368306260) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 1080966172667183162) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 6051198665889813790732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490127) (lf 108861718052886) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7010555466210603302938) (lf 1138821)) (node (lf 7046832169) (lf 1144031961552699397) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 9150666026733141884986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 84671790792716) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3624255493) (lf 792724800190939174) (lf 13624369291)) (node (lf 3691405347) (lf 1144016568389681198) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 1026938369496236116) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 84671925010446) (lf 958547) (lf 958547))) (node (node (lf 117657945956486) (lf 102263507337270) (lf 936853182406590526) (lf 117657945956486)) (node (lf 11584834534455804051498) (lf 9371864822732938641460) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454455960) (lf 1044959917515800588) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238713) (lf 7305586274501646270484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228079639) (lf 1026932874287022156) (lf 4228079639) (lf 4228079639)) (node (lf 97926681079912863791333380) (lf 136347495596086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 15235072038) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440943) (lf 84672461881366) (lf 3440943) (lf 3440943)))) (node (node (node (lf 172037) (lf 3359083) (lf 114359544709146) (lf 172037)) (node (lf 1400995) (lf 1117018059967332359) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132620) (lf 1117004865827668044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 101164465455116) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 117656670355502) (lf 11140841510) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 117653516222510) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400518164) (lf 1144040757645852756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859795) (lf 7231871352502177021966) (lf 1859795) (lf 1859795))) (node (node (lf 14563877015) (lf 126452763508790) (lf 118760409858116) (lf 14563877015)) (node (lf 4094124085) (lf 8855401024664405458996) (lf 4094124085) (lf 4094124085)) (node (lf 761941) (lf 1022425976996937748) (lf 761941) (lf 761941)) (node (lf 1720444884563640414) (lf 8117288049742616723476) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 794657) (lf 125353386082382) (lf 794657) (lf 794657)) (node (lf 118210990497987) (lf 1144039658134208566) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214755541699262988326) (lf 1022438074980466758) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522871) (lf 7305658333195195957270) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598023) (lf 3375481) (lf 846764697184600096) (lf 598023)) (node (lf 15906349197) (lf 1144046255673950320) (lf 15906349197) (lf 15906349197)) (node (lf 53331750412365) (lf 9371981929517390020684) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8560280119092047478796) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 98959670804485) (lf 7674701319752812838968) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1117018059967332398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 9372062999808240975958) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114357) (lf 8560136005003482988558) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241394715) (lf 102263641718842) (lf 990906273539784784) (lf 6241394715)) (node (lf 8523341879) (lf 9372026952319524274228) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 1022405086678351898) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 828743701605318676) (lf 3178761) (lf 3178761))) (node (node (lf 10773132748219717271556) (lf 123154362794068) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028805) (lf 102260219166778) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 15571116136) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 7674701301061115166742) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 3408255) (lf 972865486751203360) (lf 1253521)) (node (lf 1450033) (lf 5637586990) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1144031961552699470) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 6789077437138304417806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1026919677798285317) (lf 7969885255928744820796) (lf 1220629)) (node (lf 66524279136309) (lf 1144013269854765108) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 9372063007504822370404) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130775) (lf 108861181181966) (lf 16712130775) (lf 16712130775))) (node (node (lf 6241624077) (lf 1080966174210916410) (lf 6241624077) (lf 6241624077)) (node (lf 104466222612640) (lf 1026932871938015286) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709823844560) (lf 1022438072430329888) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440925) (lf 8117504222524730900500) (lf 3440925) (lf 3440925))) (node (node (lf 88859811084653856798556166) (lf 139646903238740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214723) (lf 8486466146488078221370) (lf 5302214723) (lf 5302214723)) (node (lf 136904835915945) (lf 7674512144379207122956) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375445) (lf 972859989193064470) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 101165404979226) (lf 1138823)) (node (lf 12416524455) (lf 1035951066443415557) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 963882476215320652) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 7674566187574735667212) (lf 909355) (lf 909355))) (node (node (lf 5167521805) (lf 102263507337262) (lf 7674674288259443916838) (lf 5167521805)) (node (lf 12148170915) (lf 1008918473160097838) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1144031961552699476) (lf 48933972369477) (lf 48933972369477)) (node (lf 974899) (lf 7010483402019495477262) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 5234933765) (lf 990896377935134782) (lf 2214797335)) (node (lf 11584834533905444192282) (lf 1026919677798498356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14765670554) (lf 1022420479036063758) (lf 14765670554) (lf 14765670554)) (node (lf 1121531563521933496) (lf 82473304375316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375858203) (lf 1117004865827602437) (lf 6375858203) (lf 6375858203)) (node (lf 125907840311491) (lf 1035945568885194806) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 1022420481854636088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 7010483406417541988374) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3285391) (lf 120956614574106) (lf 1220741)) (node (lf 12550758539) (lf 1080990361923141637) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784583) (lf 8855401037858544992332) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 8117423153333391573004) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 125353251864622) (lf 103365904662576) (lf 2214731789)) (node (lf 103915996995749) (lf 136347495596078) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 8412724221582542372950) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 131950455947318) (lf 8117504250012521594950) (lf 12416458905)) (node (lf 1548475) (lf 8486511179185817124916) (lf 1548475) (lf 1548475)) (node (lf 53332690001999) (lf 124804502634516) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884494345342271550) (lf 7231862348601457147924) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15100813457) (lf 131948912164869) (lf 15100813457) (lf 15100813457)) (node (lf 963880284776317062) (lf 1117024657037197366) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 135805324288199) (lf 124808529166416) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309881) (lf 96767089967126) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598021) (lf 3473785) (lf 104464342564896) (lf 598021)) (node (lf 1062952877965000844) (lf 1144050653720461432) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62128917192783) (lf 117653516222542) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 5534689832924518449166) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674638256168252850316) (lf 837768490630152199) (lf 107764488110136) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 1117024657037197358) (lf 34638441930791) (lf 34638441930791)) (node (lf 972895731106496662) (lf 9371972933313251541088) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817079) (lf 7674701296663068655630) (lf 8523817079) (lf 8523817079))) (node (node (lf 4093861901) (lf 963872583764852794) (lf 120960775323736) (lf 4093861901)) (node (lf 12819341497) (lf 102260219002934) (lf 12819341497) (lf 12819341497)) (node (lf 53332555800609) (lf 1022431474957811738) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 846758100114833428) (lf 3293449) (lf 3293449))) (node (node (lf 15369281699) (lf 125353386082388) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 1035930175722340410) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 6493893502061884063756) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 8560145016600784257046) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646745) (lf 3539327) (lf 10738188320) (lf 1646745)) (node (lf 11216124826914795094032) (lf 131948911968302) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 1144037459110920270) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7305586271203111387150) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 972880879913992252) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 7896044232040197341236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 9372063014101892137072) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050661371723990) (lf 972855591146553358) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164998019837231116) (lf 1144016568389681157) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4765294659) (lf 1144026463994478646) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 1022408385884373028) (lf 123709555343520) (lf 123709555343520)) (node (lf 3408159) (lf 990873288190951444) (lf 3408159) (lf 3408159))) (node (node (lf 1035920284480454790) (lf 1008923970718318599) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 8412724206189379584058) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 5903633720499123699724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 10067099670) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 7674701303260138422298) (lf 1204363)) (node (lf 15637749925) (lf 1117015861950873696) (lf 15637749925) (lf 15637749925)) (node (lf 130306960662733) (lf 1080976068271784012) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 7674584201973245181964) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 5234868229) (lf 103365233573926) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 1144026463994478638) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076821) (lf 1117015860944044116) (lf 51133264076821) (lf 51133264076821)) (node (lf 13651122103079349665842) (lf 8117288046444081840142) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3825410069) (lf 8926167094) (lf 7674737355146901635140) (lf 3825410069)) (node (lf 105015911276699) (lf 963869282075836468) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 1022399588717477908) (lf 1810525) (lf 1810525)) (node (lf 1121530463204868280) (lf 7674539170375017906196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6375858191) (lf 1144026464598868044) (lf 6375858191) (lf 6375858191)) (node (lf 1026930679425286276) (lf 1026943867054456886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 1022431477239513148) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 8117288050842128351254) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3457393) (lf 6789149504627947126816) (lf 188423)) (node (lf 12684976269) (lf 1117019160351539302) (lf 12684976269) (lf 12684976269)) (node (lf 43435743043599) (lf 9150593979034708475980) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 107761535320076) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 131950321729582) (lf 936845485825196080) (lf 5436088337)) (node (lf 101716973625493) (lf 1117010363385823278) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 8486529212276024311894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 6936804512115580141582) (lf 8121131061) (lf 8121131061))) (node (node (lf 483355) (lf 139646903238710) (lf 118760544075846) (lf 483355)) (node (lf 34638576148527) (lf 8486529193584326639668) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523620447) (lf 1022408384944848918) (lf 8523620447) (lf 8523620447)) (node (lf 17114710206) (lf 6789149498030877360148) (lf 17114710206) (lf 17114710206))) (node (node (lf 3422855203) (lf 136347495546887) (lf 3422855203) (lf 3422855203)) (node (lf 1035945575395639430) (lf 918836584202731578) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 1022438076188426328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 828744801116946454) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187975) (lf 3391869) (lf 8560172043696106668064) (lf 1187975)) (node (lf 34637904994343) (lf 98961684070446) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395921) (lf 131948912214094) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735119) (lf 6936642382528994508814) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 98964972617780) (lf 120958627840056) (lf 12013707411)) (node (lf 30239992635415) (lf 98961281433652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 9150666047623862812768) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800679) (lf 8560145012202737745934) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093911061) (lf 1008908577555300359) (lf 127558113624156) (lf 4093911061)) (node (lf 12819308705) (lf 1035930175722176566) (lf 12819308705) (lf 12819308705)) (node (lf 106389051217826615441096736) (lf 1044959918455324698) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3277077) (lf 855765299369590804) (lf 3277077) (lf 3277077))) (node (node (lf 15369412773) (lf 131948912214021) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 963872580610719802) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 639588119208902668) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490125) (lf 107762206408726) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 9060384773) (lf 7010609514903689986084) (lf 9597722763)) (node (lf 1974449) (lf 102259816349742) (lf 1974449) (lf 1974449)) (node (lf 1080987069898653840) (lf 1144039658134208590) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919587536) (lf 675618015739559950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966248267908) (lf 1116991671687872517) (lf 12617236540) (lf 98966248267908)) (node (lf 12416622761) (lf 9150422829054728552500) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 1022405085738827788) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 120955809267726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375612443) (lf 112159246368844) (lf 6375612443) (lf 6375612443)) (node (lf 13624729795) (lf 125351037091894) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1044959919126413348) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 5903651740395191353366) (lf 3178789) (lf 3178789))) (node (node (lf 2751782949) (lf 1035945568885194757) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688581) (lf 9371954898024021098554) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063176) (lf 675616916227932172) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473751) (lf 7231844337501482516506) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 87971265249306) (lf 155655)) (node (lf 3825541157) (lf 1080981567373705302) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 8855473085556978401338) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 7674539165976971395084) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476787339) (lf 139647037456389) (lf 11006623780) (lf 11476787339)) (node (lf 3691421747) (lf 1035930175722176558) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 1144046255204073550) (lf 5704933443) (lf 5704933443)) (node (lf 1085497268139327664) (lf 7969687072256372719630) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83573018345606) (lf 1144013270325116980) (lf 891817186132803646) (lf 83573018345606)) (node (lf 1116994424494424216) (lf 8265060178308352278580) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117015867454570648) (lf 1022431474018287628) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456441) (lf 6789077440436839301140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375612431) (lf 963882476215304197) (lf 6375612431) (lf 6375612431)) (node (lf 55531042054213) (lf 123151745450038) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 1022425978204897318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 8117261029244364079126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3424615) (lf 104463939911706) (lf 1597603)) (node (lf 1400875) (lf 1080989262411497477) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1026932871938080844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 96766418878476) (lf 1958091) (lf 1958091))) (node (node (lf 9664848006) (lf 8926167086) (lf 114360350015526) (lf 9664848006)) (node (lf 33538661720085) (lf 131948912164910) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 1144039658134208596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 90169483231246) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 125351036895237) (lf 8560226106682844512324) (lf 10268893333)) (node (lf 846779546229620890) (lf 1116991671688134708) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794717) (lf 1022413882368851988) (lf 794717) (lf 794717)) (node (lf 1711431637323710524) (lf 6936696429023057936404) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10551960982613441822734) (lf 123154362794062) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 56630687948871) (lf 1035953265466703926) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 15235317828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 90170020102166) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3473779) (lf 828750298675085344) (lf 1368199)) (node (lf 15906250893) (lf 1117024657909678192) (lf 15906250893) (lf 15906250893)) (node (lf 100949364644899552838074382) (lf 9371972922318135263308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 114358605185036) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 139646432821253) (lf 127555160834096) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1144037459110920238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 9371981935014948159574) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 7010609502809062080526) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813717) (lf 918836587625283642) (lf 972891875030270032) (lf 2214813717)) (node (lf 8523341883) (lf 9150620987438333214772) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 82470016630806) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 96766955749396) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 117653516222469) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 8855355991966666555450) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 14764761180) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 8117414151631694954518) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3539325) (lf 108862389141536) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 102258474139694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461164236816) (lf 1035945568885194830) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718439) (lf 81373390077966) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 98965106884660) (lf 104466221613116) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1035926877187260468) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882121) (lf 9371981942711529554020) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 107761669537806) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093812749) (lf 1035930177937129530) (lf 4093812749) (lf 4093812749)) (node (lf 12416589985) (lf 112155823800374) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 1022425977802244128) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 891794096388620308) (lf 3277079) (lf 3277079))) (node (node (lf 56628540137507) (lf 136347495596039) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638143177) (lf 1116994970223018042) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 6936642381429482881036) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 8117504223624242528278) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 792718203121172506) (lf 1204357)) (node (lf 7046897705) (lf 1144031961552699399) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939107644646129676) (lf 9372026955618059157562) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 6493974566855176880140) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 8925921326) (lf 8560081975002093977638) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 112155421147182) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 1035945568885194836) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 6493974567954688507918) (lf 958515) (lf 958515))) (node (node (lf 117657878806662) (lf 102263641554998) (lf 114361960628286) (lf 117657878806662)) (node (lf 11584834534455804051482) (lf 98961684283444) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832787611) (lf 15234859020) (lf 14832787611) (lf 14832787611)) (node (lf 136905641107641) (lf 7674521155976508391444) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375563287) (lf 1035940071326973957) (lf 6375563287) (lf 6375563287)) (node (lf 97926681115941660810297348) (lf 139646433132598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1022420481317765168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 6493974572352735019030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3391851) (lf 972862188216320026) (lf 303109)) (node (lf 1532075) (lf 1144039658134208517) (lf 1532075) (lf 1532075)) (node (lf 8707854107422429315212) (lf 1144026463994544204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 8117414146134136815628) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 117656804573230) (lf 127554489745446) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 123151745450030) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1117024657037197396) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8117315068041846112270) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 131948911968261) (lf 120959433146436) (lf 10805780629)) (node (lf 499771) (lf 9150548929844295155764) (lf 499771) (lf 499771)) (node (lf 761933) (lf 1022431474555158548) (lf 761933) (lf 761933)) (node (lf 1720444884563640382) (lf 720657310548230164) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6509830169) (lf 126450682937349) (lf 6509830169) (lf 6509830169)) (node (lf 127007083520195) (lf 1080990361923141686) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563297027211302) (lf 124807858077766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 7674593214670058078230) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139269) (lf 3408249) (lf 103364830920736) (lf 139269)) (node (lf 846773498378748044) (lf 1144046255204073479) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843434573) (lf 9150666036628746534988) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 120955675049996) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 98964972421172) (lf 8117423177522647384120) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 1144039658134208558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 8486529217773582450784) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 103363622961166) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111373) (lf 102263507550266) (lf 120960238452816) (lf 1812111373)) (node (lf 8523341871) (lf 9372062981116543303732) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 1022418280818081818) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414891845003001860) (lf 125351037140997) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 963872580610670650) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 5460875833932270125068) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211591) (lf 7969849206241004863510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384593) (lf 3441023) (lf 118757993938976) (lf 1384593)) (node (lf 62125695688745) (lf 117653515976750) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556881) (lf 1026943867054456910) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 6936651389728249266190) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704458261) (lf 1026919680013271092) (lf 891816086621175868) (lf 5704458261)) (node (lf 66524279136297) (lf 7527109350565335220276) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865689) (lf 9150666050922397696102) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783975) (lf 8117504219226196017166) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164982626674442252) (lf 1116994970222804997) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 104466222547104) (lf 1035940071326974006) (lf 104466222547104) (lf 104466222547104)) (node (lf 1013430876934635680) (lf 124805307940896) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490077) (lf 936830092662407188) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 139646433132551) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214667) (lf 8855401027962940342330) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803301) (lf 8117234002149041668108) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 118757322850326) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7674692296060883664922) (lf 1204359)) (node (lf 15637749927) (lf 1117015860944044037) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 1008918473160114252) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 8117288045344570212364) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 102263641554990) (lf 8560118003799113007142) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 1026932871938015278) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 1026943867054456916) (lf 48933972369429) (lf 48933972369429)) (node (lf 811091) (lf 7231844330904412749838) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 8926117942) (lf 120959030493246) (lf 3825410071)) (node (lf 105016045559963) (lf 1080962874132250676) (lf 105016045559963) (lf 105016045559963)) (node (lf 14765605018) (lf 1022431474152505358) (lf 14765605018) (lf 14765605018)) (node (lf 1121531563521802424) (lf 5903651739295679725588) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228046863) (lf 1144026463994478597) (lf 4228046863) (lf 4228046863)) (node (lf 125907840344261) (lf 1080981565829988406) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 15235219512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260721) (lf 7231844335302459260950) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1351813) (lf 3375473) (lf 10335535130) (lf 1351813)) (node (lf 11879669925) (lf 1080990363332509798) (lf 11879669925) (lf 11879669925)) (node (lf 44535523106831) (lf 9150548943038434689100) (lf 44535523106831) (lf 44535523106831)) (node (lf 925805) (lf 855760901323079692) (lf 925805) (lf 925805))) (node (node (lf 3288473613) (lf 126450682675205) (lf 855780692532379696) (lf 3288473613)) (node (lf 103916265447589) (lf 139646433132590) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 8486511197877514797142) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 792711606051405838) (lf 991349) (lf 991349))) (node (node (lf 14563942553) (lf 136347495350277) (lf 936857580453101638) (lf 14563942553)) (node (lf 12685107381) (lf 8855446060660679245876) (lf 12685107381) (lf 12685107381)) (node (lf 6510338135) (lf 1044959918052671508) (lf 6510338135) (lf 6510338135)) (node (lf 17114775790) (lf 7305649324896429572116) (lf 17114775790) (lf 17114775790))) (node (node (lf 123156108083344) (lf 131950321729614) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035937878814244998) (lf 1144046255204073526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608413863) (lf 1044959922079203408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 6936804516513626652694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598057) (lf 3187075) (lf 7305793446681575456800) (lf 598057)) (node (lf 1062952877562298508) (lf 1144050653250650119) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62127843434513) (lf 123151745450062) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 5682263785514463297550) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 918833285130780677) (lf 114361557975096) (lf 1543675923)) (node (lf 34638441930775) (lf 1144046255204073518) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270019068054) (lf 8855473106447699329120) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 7969849201842958352398) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241345549) (lf 963872583899070522) (lf 14496284760) (lf 6241345549)) (node (lf 12819341489) (lf 963872580610506806) (lf 12819341489) (lf 12819341489)) (node (lf 53332555735073) (lf 1022435873004388378) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326217) (lf 8560136008302017871892) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 126450682986501) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1080966172667134010) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 7010402336126691033100) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375437) (lf 104463671476246) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646761) (lf 9060073477) (lf 127554087092256) (lf 1646761)) (node (lf 1369155862660448272) (lf 136347495350318) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1080987069898653896) (lf 1035953265466703950) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 7674521152677973508110) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83572884127876) (lf 1080962874132037637) (lf 118759872987196) (lf 83572884127876)) (node (lf 94300641405253634983526424) (lf 8264979113515059462196) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930391) (lf 1022398488668962828) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 118756785979406) (lf 2039929) (lf 2039929))) (node (node (lf 2214813719) (lf 1144016568860000314) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 5637783606) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 1022420480512458788) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440927) (lf 120956211920916) (lf 3440927) (lf 3440927))) (node (node (lf 126455112851590) (lf 1008923973335646294) (lf 126455112851590) (lf 126455112851590)) (node (lf 1663171) (lf 8486511182484352008250) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 7010438364923710062604) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 127553416003606) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 7969849208440028119066) (lf 1335435)) (node (lf 12416589993) (lf 1144037459580928096) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 1117004865827618892) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 8117306059743079727116) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 8926117934) (lf 7674701309857208188966) (lf 1171471)) (node (lf 1482805) (lf 5637783598) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1144037459110920276) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 720654012013346830) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 9060384822) (lf 891820484667686980) (lf 5972893717)) (node (lf 105015911211163) (lf 1008905279020630068) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555767885) (lf 1022401787740766228) (lf 53332555767885) (lf 53332555767885)) (node (lf 208914994790492) (lf 8117261028144852451348) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10551960966120767406094) (lf 5637783557) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1026932878448541828) (lf 1035951066443415606) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8707908163813707907236) (lf 1022435875286089788) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 720658410059857942) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3482023) (lf 91270202834976) (lf 319495)) (node (lf 12685025445) (lf 1144040757645852677) (lf 12685025445) (lf 12685025445)) (node (lf 52232104501263) (lf 9371954907919625748556) (lf 52232104501263) (lf 52232104501263)) (node (lf 893005) (lf 8117459182130410602508) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 131948911902727) (lf 972874282844225584) (lf 5436219409)) (node (lf 134702591025317) (lf 1026943867054456878) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 8855464093750886432854) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 7010591488410552565774) (lf 958565) (lf 958565))) (node (node (lf 3959644171) (lf 139646432886791) (lf 990900775981645894) (lf 3959644171)) (node (lf 4228341815) (lf 8855464075059188760628) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 1022420479572934678) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204243271870) (lf 7010510426915794632724) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11208532131) (lf 136348502523982) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 7896125300132025040954) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 124809066037336) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 101165136543766) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253511) (lf 3416479) (lf 107762877497376) (lf 1253511)) (node (lf 26941189316623) (lf 1008905279020367918) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 136347495596110) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 7010429358823966933006) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 98965106835508) (lf 12348801080) (lf 14161191059)) (node (lf 34638307581975) (lf 98961684086836) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 9372026976508780085344) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 104463134605326) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241394709) (lf 1008908580172857402) (lf 15570108510) (lf 6241394709)) (node (lf 12819243169) (lf 1080966172666970166) (lf 12819243169) (lf 12819243169)) (node (lf 12986944728738600517664) (lf 15234973722) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293461) (lf 104463537258516) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 131950321729620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1008908577555513402) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 78074720927756) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359055) (lf 8117459187627968741398) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10403029131) (lf 8926167047) (lf 103365099356196) (lf 10403029131)) (node (lf 16174686353) (lf 102260219002926) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898621072) (lf 1080990361923141710) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919587504) (lf 82472901722126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 1116991672560844852) (lf 127555966140476) (lf 1237015)) (node (lf 12416622745) (lf 9371783757939645825076) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930377) (lf 1022407284762116108) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466033208) (lf 9530228750) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214780943) (lf 112155823800325) (lf 2214780943) (lf 2214780943)) (node (lf 14161600707) (lf 131948912164918) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 15235055652) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 6493947550754970746902) (lf 3195173) (lf 3195173))) (node (node (lf 3288670247) (lf 1035945570965700694) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 8486529196882861523002) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579048063144) (lf 82472767504396) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490135) (lf 7305631313796454940698) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548871) (lf 3293529) (lf 6789149501329412243482) (lf 548871)) (node (lf 7046766629) (lf 1117010363385823237) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 9150620990736868098106) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909421) (lf 8117261023746805940236) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 98959536537605) (lf 127554355527716) (lf 13624270987)) (node (lf 3959857203) (lf 1080966172666970158) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 1144050653250650190) (lf 5704933395) (lf 5704933395)) (node (lf 974965) (lf 8117261024846317568014) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 108864402407486) (lf 963853893275631750)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 1022435872064864268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905775325369) (lf 6936651393026784149524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375858209) (lf 963882479503720524) (lf 6375858209) (lf 6375858209)) (node (lf 55531042086981) (lf 125351037141046) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359023) (lf 693636812295585814) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 891797394923503642) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1080989263820882020) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 1035940071327039564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 7674674273965792755724) (lf 1958059) (lf 1958059))) (node (node (lf 9597698182) (lf 9060384814) (lf 118758396592166) (lf 9597698182)) (node (lf 93091568025198314593337380) (lf 136347495546926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 1080990361923141716) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 6936723447322287325198) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 125353251864630) (lf 114362363281476) (lf 10805780631)) (node (lf 1548349) (lf 1144013269855010868) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1022418280415428628) (lf 6241820749) (lf 6241820749)) (node (lf 1711431637323710524) (lf 7010483405318030360596) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1318945) (lf 125351037091845) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1080989262411497526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 6936723451720333836310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3506547) (lf 101165807632416) (lf 1630343)) (node (lf 12684927117) (lf 1117024658043895920) (lf 12684927117) (lf 12684927117)) (node (lf 1712209) (lf 8855473095452583051340) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 118756651761676) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 139646903238702) (lf 7010609525898806263864) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1035953265466703918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 9150666042126304673878) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 8117414147233648443406) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813709) (lf 102259816349701) (lf 8560262142076933308496) (lf 2214813709)) (node (lf 4228309039) (lf 9371981916323250487348) (lf 4228309039) (lf 4228309039)) (node (lf 53332690051161) (lf 124804636852246) (lf 53332690051161) (lf 53332690051161)) (node (lf 3547567) (lf 7010591491709087449108) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 117656804573268) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 9150503897146556252218) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 15235514460) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260741) (lf 846759199626461206) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384581) (lf 3359103) (lf 936836689732173856) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 112155286749230) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556937) (lf 1080981565829988430) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654084813030) (lf 5903633721598635327502) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 14161240211) (lf 963869282075574277) (lf 882808887366418492) (lf 14161240211)) (node (lf 1515577) (lf 1080962874132054068) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 9150666049822886068324) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114800375) (lf 8117459183229922230286) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241296397) (lf 1080966172666970117) (lf 6241296397) (lf 6241296397)) (node (lf 855787295642878112) (lf 963882476215304246) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890896033) (lf 1022431475360464928) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 8560181044298291658772) (lf 3293463) (lf 3293463))) (node (node (lf 56628540203047) (lf 136348502523988) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1144016568389894202) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 7010429357724455305228) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260753) (lf 936831192174034966) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 96767358402586) (lf 1335429)) (node (lf 11342766245) (lf 1144031962157006934) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 9372062984415078187066) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909411) (lf 6936696424625011425292) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 9060139054) (lf 96768163708966) (lf 1155085)) (node (lf 3959840787) (lf 112155823800366) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 1080981565829988436) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 6789122473134578204686) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 112155286749189) (lf 972881979425620030) (lf 1253401)) (node (lf 11584834534455803985946) (lf 963869282075787316) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832722075) (lf 1022398488803180558) (lf 14832722075) (lf 14832722075)) (node (lf 136904835801273) (lf 8117243013746342936596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228079631) (lf 1035940073407561804) (lf 4228079631) (lf 4228079631)) (node (lf 112713432342723) (lf 1008923970718318646) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132933) (lf 1044959919931719728) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506479) (lf 6789122477532624715798) (lf 3506479) (lf 3506479)))) (node (node (node (lf 565253) (lf 3457387) (lf 118757591285786) (lf 565253)) (node (lf 1400971) (lf 1144039658604183652) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898083468) (lf 8412679180088710447180) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986468854513834) (lf 846753702068322316) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 3288473615) (lf 123154228576302) (lf 8560118009296671146032) (lf 3288473615)) (node (lf 103916265447603) (lf 125351037141038) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587207) (lf 1144046255204073556) (lf 48934106587207) (lf 48934106587207)) (node (lf 1728691) (lf 747675609777618958) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 131950321729590) (lf 13154107460) (lf 12416393365)) (node (lf 499765) (lf 9371909858729212428340) (lf 499765) (lf 499765)) (node (lf 15101305037) (lf 1022435872601735188) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884563509310) (lf 87970862596116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6509830161) (lf 126452763508814) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1117019159478976566) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 15235334214) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 91269531746326) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204805) (lf 3424633) (lf 8117423164328507850784) (lf 204805)) (node (lf 1062952877965000868) (lf 1144046255808168048) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535523155985) (lf 9372026965513663807564) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523751535) (lf 9396011020) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 837768490630152197) (lf 855785090578890808) (lf 14027071633)) (node (lf 31339772796967) (lf 1080990361923141678) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 8855464099248444571744) (lf 135804116066455) (lf 135804116066455)) (node (lf 136355885383860) (lf 7231979438893234110478) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 4093861909) (lf 102263641767994) (lf 13959413840) (lf 4093861909)) (node (lf 17114325179) (lf 918836583665713206) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 1022420479841370138) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 7010609506107596963860) (lf 3227913) (lf 3227913))) (node (node (lf 11342749859) (lf 125353251864660) (lf 11342749859) (lf 11342749859)) (node (lf 7047094345) (lf 1008908577555464250) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 5534662810227242549260) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227975) (lf 8117423158830949711894) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646737) (lf 3473791) (lf 990879885260718112) (lf 1646737)) (node (lf 62125695688721) (lf 123151745204270) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579089) (lf 1080987063388209230) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 7010438366023221690382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5704687637) (lf 1026919677798285319) (lf 108864268189756) (lf 5704687637)) (node (lf 66524279136281) (lf 837768491972378676) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 9372026979807314968678) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 936826794127523854) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164998020239933460) (lf 1116994971095728186) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 104465954111648) (lf 1080976068271767606) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709823844512) (lf 1044959918857977888) (lf 123709823844512) (lf 123709823844512)) (node (lf 3522845) (lf 114359142055956) (lf 3522845) (lf 3522845))) (node (node (lf 92370185240710) (lf 139647037456468) (lf 92370185240710) (lf 92370185240710)) (node (lf 13758980291) (lf 9150548933142830039098) (lf 13758980291) (lf 13758980291)) (node (lf 132506789388489) (lf 666609716973174796) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424597) (lf 990874387702579222) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 846761398649716762) (lf 1335431)) (node (lf 11879653541) (lf 1117015861816655968) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323589) (lf 1026932871938031692) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 720652912501719052) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 112155286683653) (lf 101166210285606) (lf 13758472331)) (node (lf 12550824099) (lf 1080976068271767598) (lf 12550824099) (lf 12550824099)) (node (lf 51132995625029) (lf 1035951066443415636) (lf 51132995625029) (lf 51132995625029)) (node (lf 811059) (lf 7674566188674247294990) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 9060335670) (lf 12751454270) (lf 5972893719)) (node (lf 103916399648923) (lf 1116991671688085556) (lf 103916399648923) (lf 103916399648923)) (node (lf 120960373571738) (lf 124804099981326) (lf 120960373571738) (lf 120960373571738)) (node (lf 9187586568371679461560) (lf 6936669407425293664276) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375530511) (lf 1144026464464650316) (lf 6375530511) (lf 6375530511)) (node (lf 918844288368394372) (lf 1117010363385823286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705543946405) (lf 1022421581634715708) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309873) (lf 7674566193072293806102) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3408241) (lf 127553684439066) (lf 1613957)) (node (lf 11879669901) (lf 1080990363466727526) (lf 11879669901) (lf 11879669901)) (node (lf 52232238784527) (lf 9371909871923351961676) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194637) (lf 104463000387596) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 126452763508782) (lf 104465416306736) (lf 5435957261)) (node (lf 103916265447573) (lf 1008923970718318638) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 8855446079352376918102) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 8560081961807954444302) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 136348368306230) (lf 114362497499206) (lf 14564139161)) (node (lf 1548469) (lf 9150593965840568942644) (lf 1548469) (lf 1548469)) (node (lf 69825498701903) (lf 15234924564) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204243271870) (lf 7674584206371291693076) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1335331) (lf 131950455947342) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1144050653250650166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 15235416144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 7010591492808599076886) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 7674728328156437577760) (lf 79791760605869320014184452)) (node (lf 1062952877964951692) (lf 98959670804526) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 53331750395977) (lf 125351037141070) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 5903624714399380570126) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 918833288956182580) (lf 118759604551736) (lf 10134659219)) (node (lf 31339772698647) (lf 1144050653250650158) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 9150621011627589025888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 8117423154432903200782) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241624091) (lf 1008908577555300357) (lf 127557845188696) (lf 6241624091)) (node (lf 12819341473) (lf 1008908577555300406) (lf 12819341473) (lf 12819341473)) (node (lf 53332287299617) (lf 1022438072027676698) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195149) (lf 103364025614356) (lf 3195149) (lf 3195149))) (node (node (lf 12148088997) (lf 126452763508820) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 1116994970222968890) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 7305550241306580729868) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440973) (lf 7305793441184017317910) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7379454317793767374980) (lf 9060139013) (lf 91270471270436) (lf 7379454317793767374980)) (node (lf 1450153) (lf 139646432886830) (lf 1450153) (lf 1450153)) (node (lf 1008921229187940496) (lf 1080989262411497550) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057660081) (lf 7969669057857863204878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810731505810817156) (lf 1080962875541815348) (lf 990895278423507004) (lf 810731505810817156)) (node (lf 11511308765289750265880) (lf 8486340042399976734772) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 1022399588180606988) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 990869989656068110) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813711) (lf 1144016568994218042) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 117653516173366) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022424878559035428) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 9932881940) (lf 3490079) (lf 3490079))) (node (node (lf 126455045701766) (lf 1026938369496236037) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663115) (lf 8855446063959214129210) (lf 1663115) (lf 1663115)) (node (lf 136905372803273) (lf 7674521151578461880332) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408215) (lf 6936696432321592819738) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3506533) (lf 8117423161029972967450) (lf 1597579)) (node (lf 15637815465) (lf 1144037459715145824) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 1144026463994495052) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 7674593209172499939340) (lf 1941707) (lf 1941707))) (node (node (lf 5301985295) (lf 5234868231) (lf 855775194974240806) (lf 5301985295)) (node (lf 33538930286629) (lf 123151745400878) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 1035953265466703956) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 87970459942926) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 117653515976709) (lf 108864805060676) (lf 3825475609)) (node (lf 855787295844221098) (lf 1026919677798547508) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321749) (lf 1022405086275698708) (lf 6510321749) (lf 6510321749)) (node (lf 208914994790460) (lf 693635712783958036) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10551960982613844508694) (lf 9060384846) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026932878649892996) (lf 1080987063388209206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 1044959920737026108) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506485) (lf 87970996813846) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3359091) (lf 7674638256163890004000) (lf 581639)) (node (lf 11879620749) (lf 1144040758115811430) (lf 11879620749) (lf 11879620749)) (node (lf 100949364581849158054887438) (lf 8486529206778466173004) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177957) (lf 891789698342109196) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 131950455947310) (lf 118759067680816) (lf 9731956877)) (node (lf 134702591025301) (lf 1035951066443415598) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 9150611998930776129622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958549) (lf 828740403070435342) (lf 958549) (lf 958549))) (node (node (lf 12550627475) (lf 139647037456438) (lf 120959567364166) (lf 12550627475)) (node (lf 69823216705591) (lf 9150611980239078457396) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376054863) (lf 1022425977131155478) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 7305658332095684329492) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 139646433083397) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 8265060181606887161914) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 7010609507207108591638) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3441021) (lf 7674737335355692335136) (lf 1384583)) (node (lf 34637904994319) (lf 1080962874132037678) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 139646433132622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 7674512145478718750734) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403111059) (lf 98961684070405) (lf 127555697705016) (lf 10403111059)) (node (lf 93694038668630720082395158) (lf 963869282075590708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 9372063005305799114848) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 7305793436785970806798) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093911053) (lf 1026922976333217797) (lf 4093911053) (lf 4093911053)) (node (lf 12685090993) (lf 1116994970222805046) (lf 12685090993) (lf 12685090993)) (node (lf 12986944728738600452128) (lf 1022418281220735008) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326229) (lf 7305793440084505690132) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 131950455947348) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1026922976333430842) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 5682263784414951669772) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408207) (lf 891795195900248086) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11476770955) (lf 117656804573189) (lf 104464611000356) (lf 11476770955)) (node (lf 16174686377) (lf 963872580610506798) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609772716176) (lf 1117019159478976590) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 5903651735997144842254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3691192343) (lf 1116991671687872519) (lf 107764890763326) (lf 3691192343)) (node (lf 16711622837) (lf 918833285265195060) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 1022408384273760268) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 127552879132686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128791) (lf 112159112200268) (lf 4228128791) (lf 4228128791)) (node (lf 8338874188302428700867) (lf 136347495546934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 1022413883576811558) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 7231817313704694988822) (lf 3260709) (lf 3260709))) (node (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 8855464078357723643962) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 5903651734897633214476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539287) (lf 7674566195271317061658) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p34647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bea90ec8150fc547ee09b821d01a201da3dfc7c30f7d47d63248b0924ea2d34296921d10b221a443391f50c862d2432791faa4eb191c59f85770c862d2430d873b0e6a493c19c86d10dda2cb45a28ae90c9a0a24530810103ce0b9490992738f5249c641e8826a3e318648f887baa3df0cfc8f7526f85120cf4185526d90ce1ed4396926b8d260c2a8fdd1fb0e5949a68cd8858a4cf1a9c39e521d8c62487438e5265a41e18ba931c85d101d49860d5855ea4bf0e946d7525d90b21f7643487dca3ef15e48fb525b8db6195439552598186028a92bc6290d56145a92ac10105c9494e1d285a6a43b1af43238b3ea2c30f7c03b515fa2be0c948b082972439490e3a88056a2bf18b4118823322bd1ebe42487ae905b027c77e47df905a21743ef47b390161eca91dc5b50c0148e6354831ea44b193c3955201905e186247dc6630e691d2691d924310ce1d2442c88fb2402146c2979238a40348949009158a477489491d9116a4a304047f9524f8dde1cd2926c3a52281490e1a792431699485e35782970532485c28c524b8d7e2c923a0c74110b549262268670a48f1d2442c871ea45b48b43fc52458d521cf2921d22514c22ba432e91a6a33305041fb9199248308cc0a08324a47f01bc03981b4a47b08b418f51e18cb61cc247dcb3723c248f459b923b244a23ec88b51d58cc61cea47dd22511fe23ec1a78b4d15d2204c839886706ba0d6c3a490c321ba20348ea523d83562cda409c6df0e5d1d163a28812a47729841a38ae8a3ab08242af855d017a0f34091805723aa0be291ccb09164a18f491bc6bf0e3948d606f810c8a0b137c25d45018a0201cc2825233869e1cea912d225165a14fc58b5225a44a2d34918c6ef09b30d3c39c44d389b21a9c269522f8cba1b7c1a4872ca45b2144436522b8e3a1edc914c6db0caa1cb2913c7b70e3916b62bc85aca44b150c58b47278d7e1c9a911c215041e166a415c74910561862910c725243f186442c88691055487614c921b87ee485a90cc08b027e485e1fa8026a42b0fcc1f78026a42717142d45211904a21b2907c57f0b02009a906c6dd0a7a1caa905c8610fb320f43ec52098cde481e42d885d106d481632491c8a407193c3964743845a1d0a900c52b164947fe8298f5d02b238da8fec57b0c8e47228fdc33f15d11ede8ee88668f2315e430c882d0e821e24411886b04d216b421e87328e870ccc18f443b8af21edc3dd87410e861e24411882f04d216b421d86188e8f1d1c3c8478b8b521e2c412c851104947e61138262a3ef0e942d651f58dbe2ba28f9c73323b2098a8f8c83d105d47be144830aa3db114c1348617088147ae1138289062547a60958104a3cf120c25c51e5891214428f1c51b0a21478628f8b24a3bf122426d51dd90d221628edc73323b2099a3c6c83d0f1947663c6883d10dd041e05380a5003601ac08351d785ee015c8eac7b10ea320cc3a845b186ea0ed20f8c0450b6207c2166c035041e06f40ee42c385861a8c16651d38912144a06dc0dd01b61ac28e8c291063d473e01986cb01f5473635486af09a1417e1e183cd20bd46fe019812f00ed418e2da83d9237d415e2be85b70c5d415682a83c1077e415a82ad05f078e415282dd1cd20c60efc82d51cd878a0f2c82a51cb87a60f5421251c9845a18ba8dfc045237d471e022821300ed03ce06c80f2a38b082417951c381b204bc07951c187e218ba8dfc1f3004a0eda8dec04707b201da8ddd0750cd641a28dcc0d9057603ca8dbc09b0c92093a8dac31502851df642b877ca367083c02281bd03e546c6022821103e91f2e42a87caa35f119c03b41a5862606948d6c7b710ba1dca8d5c341013e06828d4c301060601da8d3c6df06961cca8d2c3e300ed18568d2872510b21d243da883f0616185434d51a58c12183434d830b108621443dc51a381ae03e28d0c06b0a05467e2448519233b0fd41da519b90d21ed223dc2890dbe0c4c8c2872c88eb11d4037847aa3331abc28c51978c5a08c411985fd8bfa14628cac44b0abd464e11683330645464614882caa31f137c2ac518d8af616628c4c3f10a2d460617f82c6a2f70f743885179a2d2203218cccef23020c628bac101033d0c6618c8c0522cf0d14196918899c3075c03b43198a7645ec18c88590e92219c8c64319a2ce0c642928ce10e421afc6534ce1a31e45d435e8ce10c8e45e28c7c22d064945d6292871d0c6218e48bc8ce086330a4418d831916861b048ba832f0e4145d628d8523188e0fc48b05167845a0c7c14891671686219c360874910b214948ba8720a30333bc8bd8cef230230148c7874910b2149419387210d820cd45a1518f90ce33bc29d918d8e5e1b7c5d65181864e46228bed1810e9221648be87b70e8221ac8c5c72f0e621a1c303871ea2fb0c34346917ca31314ec09d852523021d2442c87210d0e1a343979187861a4616435918390ba1eda8c0c7b510ce0c34349872ea2ff0a1c185517d861e183438f517b86962eb28bcc22d22ea0c9c18d832f16861b340ed9177849e0d641625175864e0c7c148832f168545ce0d5855ca2e3122428c516f8c3221ac42e882ca2db0a24188516b86ea0f4c364839aa2d321a44335167975a459636f834b0e5d458e3a28870a2c3145c3578324a2bf145c2fec48f0922009a1bdc37b077517ee2fd80750bf9) (ReplayFast.packedGroup 6 0xdfe2bf837e81f300cc07c40f5806603d2053c041014d17062be85c0a34700cc8d1410980860422086c0430219042e021810a814b010405240a38082028a07bc03301ed0416021810481f700cc07d459b8af6166a2cfc57b0b3d16fe2be85be8b7b15f42de45bb8afa16ea0eec03503b90e6601b8398872f00dc1cb439d806e0e721cdc03707350e7e01b839e8b3b15ec2ce45a18af6168295ac63f256945ae01b916aa6270d3c5ae47df8fbe1862988c52f0a21088e0ec8222a61f2e545d683b916fa219e29f924c905f0d440d9833306e10fee914886f107a20bc4338869102e15e431c86bd0b0e48ac30c83810a360fec1f3842516dd4c36112822716ba0ccc1275291864e4a4239fc3a51dd5002639f8008a61702f405053098dce1cd2983d307017202f48345307926224b43a7c0570e9e21243c98274a5ff0cdc1b840a187824aba043c0a1010a021c31740e98d6203a497f53058c5608cc11886b12607122c2468026a6034134878855721e94bfe3158629011a483a8b1c6550b511f8e32d84410e66458c3f152fd8d3e1a9438852fb810e028a8ecc65d0a86027c8d391d904d14be636485ed0e214bde1f88519063a18ba38dc71b25eb011c26952ed8cb24ba636d8732a5af160431581dd04a14aa61f4844b088145ee76e825d21411666364917b0b31498e37584d50d421c5238dc6eb09a613541be83b48e331c6434e871a9eb344142ba4e339c663d640ac904ea3e30f5c1ee837ea20b13f49544e07828a05647035007825604a438a4f6d9eda05740b08dee9edb3dcc0ac8e489e4f38447938167209d3d967b68e61086a3d927fdced9221610d488248ed9d2a3e540c48ffa908740047cd81891d351ed642c88690f6a49ba02cc033006a4b1c02c482786860cec49d47918af2196437192f6892f14ac48d4059a5d200dc95a92f10f224b8402c888911da234448286390d7a089c24b40598f224bc402c449786864bb202cd2e125d200dc95a805911662584517827b257a0d0c32e92d10b8645fc51187bb0af21b6c41e88270b52079c49340598d824b84974803100b2003c01a80670c72210c0f79007092e224c46388b704f6094419f8655044a49b224bd2e9092e0cec1a48974892f0164033800f03de401c14286390aee1b049748031006a125a421c8431119248e2b0885ba4c6216a421d2e125d2210c48583431275210e31c86c125c24ba4018803523e2197413d8251044a49b4974890a8f234ba49788037256a016400780670672248c0f790070f22222447688d111e618e411382890616079c37186590876236a3c8d2f112460164033800f03de401c19c92e9006e4ad43c888b312c2288c8bf827b0af2079c37186590f764af441e85c3104e16a23c8c2850d820ce49748031006a00dc31c8791112609ec12882250c5a0c2c3da886910b21c9428d852d25ad1e4631c8577050a1b0402c8067001e07bc803833925d200c401a92f3092f47c436f865d04f64af412885c3044a189c34092f508d61e448bf87b50f761ee4434883d10a2205c42c882f1086161c39286190d360fec24b897e8f23197436f8963128625240f383e90f214bd632e86390d8249b497a52f783ce16a297ac96312b2149491552f38dce23ea96cc1e725b14bc60188035064e4bbe13d8256a5db197493652eb9286149c4a64923a5d2248a973c6a1098a1c52491c8cd067200dc95a86c11216249c446917f0c721ed443488590e4a14b428d92e7124547c601b92b5145e09ec95e92d10b8647c451f52e9806a00c497152e7a5ba2442972c6bd0c721c7a803c57d200d4b8e13d822d04a14b8637392bea5bf41f47ab82a321914b76018803708d610ba96dc14d1a95248e2928922a2ff089c8bf52d982020e947d550078bc61ba495c4f3ba00e3cec0a2903aa5af10b444c52d59e5e4b4e70c814d20094b462f192cf8cc219f2936c71f23bb477493647e1907a1f827fbce011c1e05347fb4e01828a056470051f18c7215dc3608031006e25d48f888c7044e0a1c18583e70f6a21a440b88590b0e1c9428d83fb085a265a923d2470f69130e26186b0a3e325d44638227050e0c2c32c91f0a59b15a40da52cb85361ac2964c22706760c2a963c2ff258b0cdc16152c38c4e1a023c5c78d0f75099e32c86e303ce1e2c133478790d21e1a960c1fb1b114afe3318736a57b00c401a867d0c4e094295dc27b0cf94ae633085bca56f1bac27a8710a56b15ec36485ed0b31207641e881ca56719542d352b190921d3c02b52af88c64a2e9458056a51f015c94781caa55b206c428885ea55704a403b5297a5324a5c38a476190aa1d82954c4ff00ed4a5e099929690832174420869aa54f12d44d1475990ae1d62952c3e908114a8e27f92a188e601da3d3c8510f4d4a7e362929d90a2210c34d479b90ba1e6a94dd2710f751d5e42b8756a53304d494bc0cd00ed4a561f08710a527033c03b5291834e0dc2947c77d0e994a368c187a48ea3015c3a88804a5171d3c42487e4a5130d7c33e5287945e28c403b5285818a01da941c13700ed4a06140827f00ed49fe244837d076549f63538510a4cf1454289862524cd49ee92b85170c5e1244247822f0456009a930c52524c149e614c829724291fe63fc88510ee949de37686650e6d49563729254a47348e439b527590a21fe28fad1f50e92)) (q (ReplayFast.packedGroup 6 0x4a408253218dd61c6c0949320a68f2e7c98c90c596fa29cc8629345813e01ac0528efca68706cc8d45341844217fa99fc6b70b8e1bea99ec7970ea54cee09780f6a6730a1c1865337853600740a153358106029a139c7530f2e09ca999d0731eee051481a53318b8e4b9e31d92e6a65b076c16240a1a65a02840389331175a4cac27b8bb30c0647668ec915ca6632df4035853f0a862e545da848909ee1bbc92784d50c4a049c28885730a5e11e2997c1ab20e5214610681ff10a14cb65cf80a100d64c6453980a5105a2df2995c6eb00e213ec977c71925de1c52994c0ef15cd4c9e0419258a64b020c051532381be050a990c48d020a037c42a531f8dc221bc436927124ea211425c85c3263b137438c4bad96fa2eb45ca83b924994c6e292871ca567148c900c63d0e39028605092b324022df2989c6b90c7a4c4c985c2272615480698c8b9f0a7e150c5ca8bb5249e1bbc3129200a63314e45be531789c24552985c32d0e4a4c1e934830ea56702845398b7d2547027c948cefd2443031405252018912144428c8563044547ae06781b4a3b71d142ac518f8e8a4982417c51f231d02865d68a730cb215e48ed80a10dde431439a87390c4a2df429c8b9f09121444297882f0a362e245b78bb30d7218f41f4931321bf089c1969220a18b29cc5be809f1dfa029405380c10036020c8398105206a05d47f949339d3e05fc73e4931843e17fa496c27923d520be37784f5091a498c1da8023020902865da80a107f7150c5be422389aa078606f81048143476c5d6930b044646c49598bb314e62ed41a692ed10da202c43792710d6a028495191d9215613242d2914081432ed436d8a73069a196449690df22a216a42d391190df207841ae8123240241d477f80bb0aae027c0504223a6162ecc5398bb5069a2eb4976886f103a088c30d861d0c3e18c435a922b0c8e2ecc5398bb5069a2eb42fd8ba70b8e161c8a8911907fa0d449028b6e85e31ae427486f884474c2c5d98a73176a0d345d692ed10e21d1443587410d6a088c5cf8b8909d24a42111cbad26162ecc5398bb5069a1b6c976886f24e221b440591db262e0fec5d390c50b9a173c11186cd15ce476435a892d1262137437e82f12186453c05e874e844729cc5da834d126624bc2cd91b3222e088c4178076a18b1ad432c8933125e437c8a885a90b4e1be486282090782077c091825d260e088c77f80c100ed0fee36d86590b8e0fec2d4825921894c5e5d986b5069a2eb497688710eee21b4405886f24e21b6c32c85c30b52169c37c83a109ba4c5c5cf84e917114c5e1a684d3218615cc07e825d261b069c0d1448d89a613442468104a617476c5398bb5069a2eb43758b89262e4c2c35f930d126624bc10f827900ed4c5e5c486310c3e1afc915930f8a364792985cb890dd629cc5da834d175a1afc985930d8e321c4c27a86c9173e2e9c28f863924554c2e5d68a73176a0d349768b890dd621c43a2886b0e821afc98586c90e2a137427a8b9f2523147c39092910ab94c2e2e18a73176a0d345d68659174e17fc1fd821b26194bbe36485fea5cf0e1c2c352e38c721c92929d25317294b5e27186f8a567087c30152a394e62ed41a691171fe648041ae8efd02fa41ca929c53f16f9030e06180a4a40324cc49780c323d709dc03b51db92664c3a8ecd0dd0dee45528dcc375076d46de004874aa36b138437c443b8cbe10ea8cfc03f2615028601f80a0810f010404351638af64b5a703c4712545380632e91da90d300c48db485d868e47622ccc57b0b31099e2bc826690af1b849294855808e467a23dc33f08f521462bc9162909f1a9c973484982ba381a423c15b1c0121162bc92b2907f190c977483d8c864b8a083c043020d20ce19d91ea904304bc8dc481980fa46d22d5c5790b55161e2bb85868b4f15e42d341cd805a07320e5c02d03950e2e017838a871300bc1c4438d805e0e3204ac0290129040e01d810281e300ac07841eb807a07aa0f6c03d03d907a601e81e8875300fc1d443a7807e0e9a2d4c5790b511fb642e87ec902b217440c475590d21d523fac86910411f9e43487f48f4721a43d1477190d21dc23e3c8330f8d1dfe419877e8f2b20cc3ca47d190661f9a3e7c8330fa11e0e42487828f8721243e747ab8f861eaa3d0c7c30f411de63e187788edf1f0c3b747fd902a1ff23f9c8150fe51f6e40a87da8eef20543bb476d902a1db241dc83d2401206e41e883a90172144427479d90a21e723f7c8510fdd1f26428881a8f831f043e448098f8220223f4c7c10fd11f4e3e087d28f2f202c3cb478590161e123c0c80b0f011f1642b87c480132154004469b908e1a6a418c8450d351d5641f869a8c3320c430c40578eaa015a3a9c75300ad1d363a680568e971d2c02b5315870e18ec361840d011e09540e3858ca42719342bc92128b1315dc2c4458b8aee162a2c6c5770b194676023919ca5f7010497d51f18afe47c28f4c04323d149660209258a57315f495c52dd8c824b7293fc04724fd07c610881f0a44715ec91145b1808e16c291ac0432469483632d920ca38700cc8e15063842a418a079c03301e507be02281ee83e701140f941f7808a07da1dbc047076d0eee02383ba876b011c1da43b3808e0eca1dcc04707710dee023837a83eb01140fa409b8062026a0e2c5810389) (q (ReplayFast.packedGroup 6 0x1beaa70c5d10b0d537e35a86c114c1537640a884ca8232074a08532da2d21cb298dd32d0c6a532455986b526354cb699686352992535c53e54db8c8a1094216918d019617d42f98076a9b3095c12981d1045e009aa6bc525065a1c8aa6ac81b0cdd4cb631a94c90a4a1c8c38e86b30d7a1b045578a5b05220c9c17f932ca9a745a439554d18d820cac38f5179a2f21caaa67c1c7049d533624486b0a79f191c9e754cb867e29aaa64c51f246d0c6618c8cd4a98f1e440f388290f560b92a61d4c323d153162fc805900ed530e07080e329814b3606792cca9831c2438186b0a97f036ca5754bd8546072aa5dc1092973038c07086b0a96f1274a5ac0d501e152ce30d862508514f8e2ff93e30c0910be217861f084d52c621184130c5d52be09680f4a95b191c2cd458f8252084c18244178b1e105c1cc54ab8e1e0f9430085a10e1e524ca54c63f0c01529e2b18680a94b1b342d054a38aae4552a50c06b0a11527e20e847ea93b032c23e549b87b20ee2a4cc61b0c4a10aaa4bc4b71fd95256335915c871717141c554938e1e180aa48c0df23d1523e0708324a41318d4904548d878a4ac2a45c101286a3fb2a44c61f0c5a093a20fc411083e18baa43c22107ca1c3c3025485803201da418d2711061520e2ca839aa9030394358547f837e0772a3ec59303b951ee10781eea8f31654302547781b203d2a3ac70f06091e0603e809a8ebb1e043ae54738dde1cdaa38c07b017e028aa37c72d230b4614185546d80fe51ae065809aa8d3085c0ee5209a4121c72a33c6bf0a3e1c828b0c03722c151962ca839ea8c7122426a54618c0e1cb2a2fc755109551761448614a8b74ab42c34db5879a36d2a2cd3130e414d963609364a8af1b6c91492111089515635486af09a9514e31c930aa3730f4c8dc5451901621b2a27c1b90395513601b80310851512e1a08227235646b4187544986961b7c9f854478b861c62a22c1e710b9510e1a580a0a8830b5c134543f826203eaa1ec22d064550ee09a850300de06d2a1cc299064950de3db8720a82721648b49412a86b049c085543381820292a18c08f04a550be17187a38f461e62a16c79d055150ae07782a8a7d3112c619450589be120c28286c701de4fa23f3c4df0fce1412a14c6b50e41509e24193d8a84b0c8419186a92847189c39b542189be1572a0fc63b27f55076369872ea837037c08447e78aba1f9c4065419850a0b8aa0bcbd508962f12a0ac6d327e1504e8b280a0a3e719748f95411838e1622a07c34d0e5d502e1a6940aa81b0cac8bf540b8cba1cc2a04c5c30b11501e36a929ca80b03340da54038c1a0c42a00c32d25c94ffe3068722a7fb183439253fb870e1632982c291260a47429fcc3170d614fde04f8e9ea7eb079c92a53f3813e0fa413487470c314fc638e87b70e5d4fbe12a84210b414fb6080810b1fe54f7e27a93dea73b1ce439d86a927394fae37886b0a6df1b249b753e9894a4f9e3f687f6a7cb1b9c39c53e38dd217029f0c65d159d4f7e37593d4a6a31b049a8517783b645dc18f53dd8cb6469a9edc6e727a94f6608093d789c212ea9d7c289275d4f5636582ff0e294f4e313937ca7a31b8c3728cc2a79f076c2cd53cda4221e42939c6e303ce1e4493982e0a7970a4419053c9865e2d2a9e3c33d181908ce1198322a78b09ac9e053c3865e1b0439053c1813e197c13253bf821a48d40708320a77b1ad435f8caca7771d5442c53b980ea01c428553b783ce42829dac09f0cbe4aa23fec7fd09754ece08086e50a0b120c28253b18d6a4aca9d7c28515f146063659180a75b18b412953ab85120c329d4c12b02154e9e0638428a74b0cbc1968af8a747084c0fa53a180da01c40da539f8d3a1a8c39b939d8c4e0c7a932c141027e0c74932539b80de0e629ccc06b08fd4e5e09d830ca72b0a441634feb9fd605f47795393824e04129c8c1db271f191c2d0538d869e0fea9c5c64507354e2624184a0a70f0a44358528b879e0834230d28b08c14e1631c86bd0e39431604280a687f708b49be40a181424de45da83fb21894e0e0e8824ea6230fc4988536f8dd24dba9c0c8630eda05c28b9c4e322e54dfe9ba855ca6fb0cc48e8537b86f20e5a9bcc6ed0cca1cd29bbc2ff0e2548b691684baa6eb203c406874122d24dce38e86070e554dc61c3863b0d86120c25087f10fd620743f385870972170c1d085baa6df17749b0536d813e3b729b5c52b0e394d862dd85bf0c36488c9b081eea6d31edc38f536781de0ab29b2c0ef065e12a439293638fe6218a9b0c1bd0b354d7e143832b26b54d761ba83b2a3b7148c959844b23b6218a9adc71f24d20c329acc13b26154d5e04f8ec28ffb1ff434d534f842a181298cc1751fa92df610a81ee81434c64050807316fa431429f8543172a2ed424484f3249e1bbc312934ea6ab12747bb5353865e03bc7a95351865e1c9298ccb9f26320284039806f036a4cba9a7c4d503c214623e0c3890f82015a9a3c3d707b21c42990c8570df2494e3fa884a8b3317cc2cc43958c8a0e548c640a1a18a02841fd8bb4814343140509252a6271d0442640a181422ecc9a3924f0dde189453987390672122428885190a3614bc09c8b8926262dba86fc09f1dd12eb61f490de81434c840508baca69b14ac8ac5321a4a602869a380a109ea4c829a5c0df2693) (ReplayFast.packedGroup 6 0x26a6b1c6a50d56134468f8d671aca35a46b1955b1ad9551e15d95469b1f01ec0514d8982be33d26bfcd7f1b1e07f46c44d7f841608046bf555d9a5e155c6964d1b9a5612d468d555b886612c46294b13962603bc62b5559825a03eaaabc16f2aab1db43de555399461714654555181b203e2aa7c5c51691552659e85c71685551e2bd858111c53356aa38ccd0ba23352aa3c5c70b96333aa4fc01b0135323605c874e991715ec2be8c8d0b8e322a9e7c6a50d5613529a3cdcb1b821bdc6ca52958af6160410d81dca477086c12851c79b4a12746e04d639ac612746b4427d84fa1a028e2c57b0afe0e6a8dcc06300da032c0689162a0c737046db85571ae1370e20a83db07311f1e01987c69b7b0f6c1cd4d47825e03ea52ac3db0196106423f4a2b8af615f4030805f0bfd20266e1814b10112846065949e93cb4cf413849d1819611da4ddc6a50d3e0f8c94a48ff8d4a1a7c9a348ef8a863182471c21903b921f66d68dbd096a351a404cd5b1b8605740b08d351a161f1e06c807d241d1d7e2bd857d00e601c42ff475b87c619e43a8c0d108f916de32786d30e59165e36693ce800b00ec0028e7c899b1d44277438d8ea61ecc8e2420f8f9e2012094c2a3009703dc73240498c8e4632003c3d70a0d0016094803f1dd613342648ef50b6e23bc73280051dca45ac1ba85b90d9a16442cb8efe800b23bc73285b7007e3bac26684c91dea3bf42568129007a3acc24e887d000a238c003838d0b060b34752858505463bfc761870b0b1d001e021854d0a963a7c7788127019e01dc8e3820f1d860a8c7524005893a12b400380050092012c14e80f10eb61d7c3e38809071213bc1fc85230a8a14c477d48ef8b6e00fc77584cd09923bd4094803d1d66468c16082bf0d961b347528ec30b723b944778eff042a48ea477c6f70b0a28aa2dcc375073516de01f8eeb099a132477a8efd095a04a401e8eb300ea0ebc1ec83d507a646cc0f98eff1de23b9475280210a9616141c6849d1cca468ca5786cd0ae628421c6c0070092012c277838d0f8e2012266c4cd00e6042a266c4cd1dea00fc775803d1d66418c77f810d025200fc77580230042035c1db8e650b6e165c366839b1dca12744f289d10dee161476182bd1d49165e094803d1d66163c76186f713ca23fc24e82a31dca3a942cb839a8b6f00fc775803d1d6616dc34e86cb22d61b24aa38ee51d4a12742c289d0899b00fc775803d1d66418c77f812902560f5c084850701ae1b2c8b5870d0d9239947728ec3059a3a94151858511dd04a601e8eb3007e3bac68c8129025613241eb8109004652e42dc83b6838752e40824129807a3acc01f8eeb1a3204a426684cf0d6252e40e189bb03e601c408249bb807e3bac77e8d19099e52e477a803d1d6616d4aa493791dfe26ec37b93491d8526ee52a8543137504a601e8eb3007e3bac09485b91a3227e6a5c810c82533bd401e8eb3007e3bac8dc8ee5025246cc8318ea50b3e3bfc2c289d113f213845154129a0c6553c0948718aa9f042483180210e32553610981f2aa97035c0928108aa9316d42dc8710aa8f0774166821b0b79551614b8231063d550e2e08b7d0b7555062d0821b231954fe22c8453151954f63248254aa7705041195539826203caa70c6b729c154063739500aa6f033c068836ca74f033c9d355358c8211bc063842aa2f313a436991790ab919de06093248ce719dc339862eaa67150c29d8a9eaa630fc42978514a42f1abc90b552f869e4752a96c68306ca1c62a95d1a900ee17e438c54f5870e53d2a94c10509a5549e2a1925aaa4b1b7c39655238a861caaa69d4d3109554863789304a8131a0c0e39408aa3f198ca80551da6d21caa342d2810d071a1430d8682aa371904235867aaa3315e442b5517824e0422a8ac71d26261be2a89c6ef0e7154462d386f90742137426853218ca215e42e59320aa1f04a4085550d8fea2162a85c861103619b2a84c34f27c9541e26e84d4a42f14641fb9216aa0b122426855038c8e094a9aac5d10df144be897935522a954061a78736a9ff1be492985a6a9fb1cb4309830a892b1e74405929d0552125437e54fb8cc6493aa7cc84d0df553de27a8714a9eb161c20287db103d53ce2e1826b0cdd53b691181bd03dd5396127825504f2026aa6dc3f507314c6e98d863529b64b9435e8327065e0cb438e851b0a5614b40b194e4a2eb0d2c8ba54e58d7a18d43278a5b14fa229c4528aad151e08b4324829122be4df409f833914d61b7c396886f103a206ca728ab30ba219bc2c4826b299d539653586cb05fe4f7c1638aab246a52bc0808f9ea9b74c6c31a94e529da146c295852d155e2ab453e8a8f065a534438f8a5b0d661ad455994f10c8a0fc445288a705fe53cc27f94db0e2617d48b0846d013210aaa79d3d529e31a9c98854ed8e461c7419686bf14f95356a6a886ea9cb18d4a7283270e461c7c29586c10662296aa72c63529ca146c29594ed0e3e1acc3608a5b155e229c452915f027e076ca73c29129cd53b6295851b065e296ca768aaea9df1ddc0cf54ed85221b3445388a503b6457ca75c13f29cf4644162812f01e9539631a871d27861acc35a86bf14b6539414894e6a9d3076c323824ea9cf539c0ed8aaea9cf0bfc16254e585222b2c11691778c8e45daa71c815106d53762e8858929ba)))) (q (q (ReplayFast.packedGroup 6 0x27caf18732ac97122498854698c9254f4a348252ac93194c32e8caeac8f186c34e8736ac8b18ec3198c28ac87007411594e4aaf318cc2e295792c814da69b4872ca54311c495054d1a9a249a4a0656418b8a1e42b1fc28706524e5ab1ec27b156158ee1738368aae31744ab853f38cbe4fcaacdc5792b3553162fb94c4a44f18d4913562d8c6a58b29f7c64527dd521601b94848f830efc3e055678c3a559a001c03f000514162908504a7b31b949ec53898d7e4e22439c54110e552ae11094aaa98f1b8ca6354278dca509a995c0732655458e30e9162ac631994b1855258c9e5492949c0432525025605a8094a59b04b496654b7822e52daa5ec2052979524e1109492ac7314ec8b2533f8daa4cfa9dac5392769377e10d8ddeac2b086cb0a441787c6105ab04c3d92c1151f610d947cab4f04d4ad3408d87e60232acbc2192b2d51e610d9478a8eb0884a3a559187be5642ae3c2152b8d513e0fd944ea37318748dc54e18c665382ab9c61d2ae5546632b951890a31b6c42853dd8a864f72422c6db108920860198820ac6f04b4a3b4005807200122dcc3d30b7158d61ee91c4a7231b349c8535d87a64d72b19c3d5233916c61e985b0ac631bb4aa1562f82fa060475f5227a44e5492b03c2952c0d58b69b49524ac571efc4328720ac53466c18552338bde0e5242bc635193258a464e866310ae48cc5ee5239869e48e242bc8570f761834196926f1709215e31a8c990c723254318827b2c523274331867d0bb6325c62a85c30c12181c938885729f63222b14d62917ba0cb4b15962d28de1b7c5c2562d86862ab2b15c289170958a631a8c9904f618e464a86070c6208b4199824f170a31540e381db163a0cbc14286c10dbe548c436886b0f3a1d04153872105ce109c1b8546f8c0e1834a3754ed8d9253b4b0b5627883a1a02b12c09f0cbe0d342a1873310de1e343f0962384d2185c222562187ca142a941c21d2505587e1f18679043e1812b0ec8410f4a0b821d3c12f074d586e1e680bd0e9557261f085069bbf0f7cae443a79bbe567a107c4b10a960e9c10784ee874f12c421983a6ac331bc42df56178d92166aa32c3df28c958562ca81dca90b11ac2399485072d584e065841d0f01584600c839aac1f186c313824eac1b1bac26d51a5843e4692b05c08b011218ba23fc0cf08fd58262d783b4ab9f032cae756078526009aa3dc1bd28f558162fe9603827e009a949c12725250b9614482e5251a0c2a9c4c527271158061f48404abff481c33855fda6a20a149dd55fb8d421a9c38a484f89a61bac42784d0abf315fc2be86ab0d4a1344afbc3d50769528603794a0abe3199455146198d1e1862213c5250a56109a8bac3f10a29109e8a2851b07e24794af8943b1912272c91f85150a22123c2138aad00d64c9462a927f0a7e027c73d8ef3096a3ba2439c87322e957d61488331230121ce3bc8873234d57ce3248424abcb1504af24427a47e4e840da958d019e109aaf8c127021257be2488510884f109c9c5d38b085557b6907916b06ea1ac414b8026abd7218440e858cabc7578c0d055e9824e0782af3c57f0af601cc1cd55e5a2ca45d4af1c77710e1578634e86a9058d577e09680f528ee037428b55dd8c9210aaaedc4532bb3027c77855d79c6a059c7ad53218dc21384990408d812e08bc04651458a5a14ac61151399de6451421a9138abab19842dd55d3a4862014278548181ce520211cc2390c5d107e20f809aaba300bc1e39242ab9f106404d467587c6191c33a8604ab9b1594ae5c1350a15095e1f295ca849b09343108256ab9704d4ac655c98b2a1802a3ac13728e9571e2da81f2ab8b0f7c1cd55c387b20edaae0c04903b956fe210809aab7b04dc38783e50a0d56ee063809aab730dd41e98396ab6f0f7428155b5844201daad9c7b30ecd56c62f695af8c7e19f2ad6c3d7076556ae03d80bf013556a610d91bcab4f0f842b48508ab4b01f443451a181b24682a46c03f2919568e006801500ed5686005801300ed5666acc80f4ab3f036c07a42b1857a0ac4358559d80d601bc285559b9082208c2d65599a39e036a3e0c03f06e61f02acbc2b103b956561108600ab270adc99d407f80fe020431755918b2a0e62a41c3df290509f6321827cab1f04aca0d558d8062031c03b47cd877e0dcc1d3838987121f143e6558b8d6a1c7aac4c3d90b6a4672a3cc3df28f1561e01e95858ea61ecc179558380de01b41cd9581804a07728d0c13101e91f3e03791a0839b07ec0dc81cc80071f3c9218003074d55fe23e84770c8210b28d2c0d1234955f601783c92485377e15f8d46908f211c6ef81491bc9340e681815f029233e2abdc1dd049d55e62c49577902a208aabacd550aae354aab9c62b2ae534560568d14aae70954ab58252aae3172c64f52c18b8a31226bdc57b0afa35ce59d8b3f0b962cf26a7cd73258235ea681cd4f028e340aab7cd9302be3402ab3c62b0d5a15ec2c0869f04a6093c3e39566aadb490c37b87b105f155ae2bd858128d155a6098850aaacf0b1c0ee554f824a035c07a4d29aa9e2d12690d5671a520a7c690556785420a8c6ba4d73840e08046b94d77805e00b46bb556583724a3aab1d56302b6052468e55639a5205146a75561816602ec682555f88420e726c4cd891a0605646944d8982b63622aadc01300b6) (ReplayFast.packedGroup 6 0x5dcebb69229245644545fb886b0c7214c43a08bf327861c8457a83272722076c210883eaddf2d5c36c852b0d7249dc5fd976d17ee5bbc42c91690e5a196c5e756ef8a564f0cb7c96ef15e95d2e31f974aaee30f8c23b576f84f60da437a85012222138455b93a3276e32d2bb6c64f244d5dae0f3809f1d5120ae113882aae835d045c7576990c2217c938880b2ece49dc5ce57678d72172c32691b50b4e1be45c783a109ba5b3abb2c6f50a025d045f456d58d721744b6a53318d724cc2bb1d49109b55d860f385a8aebf210494e886b10be5182baec6d32449517e35c848328bd5d6e2be85fb1b955d6603e95baaeaf0a1c1565755869a1cb28c3c65b02760d142a191870e655556aaa8172adbf138424186b90fde202c25396df23695d4eb058142aea304ec1a291870e595d3e31d93fb25ce071c2e1960f0cf95d36a39862523c95d2e2ed867c9057197c1f4882aae9309ec1b657478a564f0aba2c62704a55d0e0779742ae6714acb99574390be1fbc2525461a8c21c72ba0c4e122215cfeb44839306fd5986b2f96610a21548e32d9522ae7b190c129573b8caa16b2b9cd3070e415cde2e88ccc871b08241c657358e3a5ccc31a8bf6ae670cb439057318a365cbe1f891e4ae5b093432381dca2ff0cac8bf572b90be4e12b94c63310755c9e35c968d2d8e32d2b92c34129a15c8e06080a2ae335c6458257219eea03bc59a571f8a4e4802409c86d10255c768f28625249d5c6e3129170ae332cd42268b10ae2f1bbc35856c18dde47948e9862907ee5b02b8ac4e10a8245520ead04903a90ace15986b08ef700d401982ca851f125442f428d851e0a34004877b03955c4e7ba9153093a44b2b88c65d0e595c3e42c91690b6d23be2a088eeac571974b15570d8c9e18d49b4532da65a216272bc09f1cad58ae32d8a9ea2ff58ac8bf570b9d9a06148265437a86e1cb2b84d0f521d212747ab570787b2134ab82c6a109b5122e26a84d309160ed2b81c141027e483ab80d60b2d814c865f48bcf26422fd2b7fd0711eea056472656fd8276512aabfd0fb1d9a065c7e4544d80d200dc01880632afe5132827ced71f9e05f482756fb8e3a4e1431e8c38adf34e145f94dff82ca37faaa1d6892a855af6b1083e52d795bde33285baa8bf1b5ca2f91b4adeb0f741cf5049806e00d42d041d583aa4122b79c6ef09a1566e1d2959aad67120cb5953d789064f5ab78c3f10855126637c84990b0d501e2bc94068f431e8443256ef8bb6165ab76d21b2dd718a435856d785121afcb6b521b8526486ab74c6bf09065adab6bc4832dad5b9e27a86eb28c55b9603984789fc317147f056e3870e5802b70c0ef12095b7e2e1838123195b7608d84a4adb71a8c3548716adb3062477b41ed8f0607b25d6c63d0cbe2eb2b6bc6e50c295b5637c849329c15b4e02280470b815b463168250ad431934b50545d8db2517224ac6d9050a12522d4c64d0b961b542d456cf8dde5412b66c6470b395b2e322918c95ef2ff42cb8af6ad9300ac01784a8ad8f172c36a86faad6f15e4b5b549f80d6527ab62c0db01f14b2e011802525955b0e2269600ad8352040a151b58d7246d2b46c6b92d195afe1c394e0a36b1b5c8da56bd80e21812b5dc44d0cd95ae632885d10c660e1c22694e3a9c2538c336443f874210fab39c5bd2ce61702b5bc6e12539596e149965aad6b199437685bcad671384252478b8f164f0224ac6b909295ac61ee8396acb708acb2d56af8c3e18b412a54a5806a00c41265049a94a41242cd56ad803e008c0a153d78dae4f5a8e0d3910b2e41261ef83969f3319048e04f958de24ae27a8c3e9081938b67a88e2d02b2412274ace95032e3e5274ccf99032e3a627c8ce911f22065c82556ab82ca059c824519f8866467ab17ce9b1f36065c83750459d1e3f1c7ddc1851cd93a3e0c0817d1d9139ae73590451f1e065c7474e6bac5e3eec0c28e6aad5337cc0b296a79e063cb40cb8e569be7385c6e881971be55a960979476ad4708b41488335064949263289248a4a7079c92956a18b9619ba8cbd197242e0c92b4fc5790dc6079cb0e54dd8c665372b4ec07f01355396a72807d04a95a6ea71866ead33186c312842486ef0ddc1ce569787ba0e6ab4ac5dd0dd216f2b49cec7209205f47e241d583aa009ab48c377072d5a3e02b87e908bd3c9e36485dd26de38ce2cd859f07a60dd432283969bcf38cc793815d02c2379ab46c6d709c21bf2b45c13101ed5a2602383b1004d5a1e3128518ad0b111c21756838fea20d2b40c5cb19c959feaa1862506fd59f6adc918d07b259dab3dc0ef169559e68e691e909b559deaa08603231959d691181f2a4a71b5432685cb0b52494c37d53218d724c82a6ad2710b5950462e886b70c6653542db826b10de5044127567387b21812b38c27b0c861a02b37c2270512079c17082632cdb1e343d4538384564e0a042d335014e0214192566b82ee3b32b34d50f02160494163566787e2190493256658da61b7c5c556638c721af42c4521b8d5e0a5490d8518acc30fdc013565f891e0fd4288565d87e24812b2dc1d1038946be23691aeacb318cc2e8881d103653841fe866c8f6b1ed438f56578c865956116824eaca7088430254d58c9e18cc2db85d129a91cde3738736aca3171c3c8564f87b20ecab26c71f0f6e4592af1c65d0a86)) (q (ReplayFast.packedGroup 6 0x198c92786b917d214ac24184e1261a509c3fb87ed19665acc0778af4a61b198c9278ab7956e2fa2659c52b0fda12841c09390956f14fc5e74815892a002419c86b92eca2fea3bac7bf10ca5cca154c775092a0024154834f19a614ac3218cdd270a218440e96bf0c9230f2154c77505520a74321881492b7089cbc94775892a002435c877505520d3cbc242a992b62054077828505d61ae4295832f05521e7442f973492b7002435c962b0db20ce4331924f0a5625644ad8bf32eea32ca4adc52b0c724d6431c85770a562bd45f484832bf925662958a812eea2ada3bac6b90012125414e8775102a0d3c1988ac519a633742e8852b0ca64e14904886104d62074b31822d299d255eb6a929c902b1ae4bcd884d00120ce429596f910c2207440a813b2ef5205636c86b912ae256c5f98a8117ee1744a7086532f1a482437c9663070a0a2c136826f0fe313b49474775892a00243ba834f0662287c50e8ac519a62054116827b2d4659c412987f10cf9205600483390cc2336463996510b8e027c4118267102a09acb3181c72cad1fc6b3397948eeb58ac331924f066e14ac00483390d721dd4196813b2dae32cca298ab68eeb198c004833912ba25645f98a8117d204043f88bbf2ebe1dd413d96710cfa0f8c5e79773013e14fc9868370aebf2094b28975eaf371d04b7cc52b2e665be2b15c49500120ce435c8bfb2f36334a9f5c13b26b52cce2be93ea892b1254b158b32af174cd477e5781813e0ce428d918902720c5499a95e302c63b32b15c6d900120ce435c962b10d61d04b7d852b2eda1c846678327065e5e04bc1d6a303b61b34a7556fb90d61d04b77c52b27092cce00484950db20ce435c8b332c575e0c3964b3390d61d042959734892b5e7c24a91450d722ccc36c8009067221648b4962b0e592cceb7d971f0e420c9c197822d04f653a45824495af3e0cccbd0979f2f165e8c36c96ef10d61d0435c852b0e3a183430486d92dde21bc938886d092a2ccc0f3879110ba170c636859716212cce6668b332c37076cb0d57a38afa5e8abc5d7a12f3e2af42bd97a300120ce455f822d04f648a4a74978b10d95e8e330965caf4318e436c800906721ae4295938527e221648b496ef2a655e7e394979d86a20022bcdc289065a04ec31c935aaaef5944abb9330a6af0bac9ab42a7802a0a9abccc0e102195e5e321867caf2b0f8c4e8579386165e469348724ae971984ba547f189c20e1c9c487f1103a4cc4bafd37917e94cb6baf86090c1e4cb438e578f827220ca409ccb50a8249d4409578d8c6a1ae438e93bb10c2217c40e880b2da9538e2e894e2af13149cbb657678c9e58b2a26c64128995d06a458fed2a1e0dc25cec6f50a022fa454084e1051f040404f8fed020e3bd2004c009051e14acba08ae101de4f0c430885f24e21fbc40592772d662e745c786d52ece1bbc95f8b9e80130a3c5d186d3051e002435c83fb15c214ac197872110b245a4a918b78ad671ae4b59428f80120ccc147561d8af2079c1a3961ca7df186c9f7577f8c6a1c729f7d499085a0f6c23e42a780ba03da147c28f00121d0c3549193257e1abc14186a307f649dc39e93350c4a144429882a7166a2b04637832f068e5dba153c51b045a1ae431a871d10c2217c938879d10165e2cbbf93ef038e5d8459982eb065e0a9abbfc6d92f120bacbbf578b94ba2afc2bc8494af135b1cb9b86faaeff2cccb288b30a9d70a44a75577385fa0bec940807708de1a029ddc57727764e126e2c2eb050a0cbca15428fae825c9c14791450a6244546e2834914ba125442f93c2851f0024199828f2e825c9cbbf80092f0e03e435c834b2ee65e02bbfc645001208b413d82532efe0db2bc3c299027e0c82bc2ccd3167218e429582eb050a0cbc077942da85a4d42147d741051e5c9abc1c64f0cb631babc0c9f116695dfe1b480992ef304cc0da577381de3d72bb7c09f1d895da601b803108595c9e35c8b390a560bac14293c301de0cbca16d42d10bd0a3eba0852b0db20a3a24ac2eb065e1252147c28f2dde21ac3a093c3270a2cc2147cabd14ba5c9c2bb82eb065e0a3aba0c3fb00115c9e9c28abcaddf0d24b88561b84f6595a9b0d18d2b724d829f5c48927d553e60f387b90f4e0b82a6ac02102854c862e586d9104a202c2d482d30df532d62a094268013002465a86b929aa4c8419e8b8f0dae47545cf97692e654c8699094d5067e32e435c973309060cfc14486d90d72217c405929d2d1a46d42bb82eb0b86334c2cb8b38a9ab544c19e9321868a2e8a65accb52a2647545fb927726415176a6a87fa996b2d5c004834b17f527ce90087b72419079624485192ef2474a004c6f52dde0794a8985012e82544c14486d90dea140493b86b922220024270976f0c8609ec19b8663064e19f4594852b027a170c17594f893e314acbb641e5aee65bba09ed1830e824ff4185400985121b6435c852b065a5cccb6b945d10c2217c42c89f313e232dc65a8487090a49c440d880b233618d42e5864d0b5219bc33697270df20c340f181e505de04f4004961aaefb20cc94d8790aef70a24b9a885923360cb4186577987e214c2bbbc52b2eeb0cb4b6b57738d725dcc5d197330da621648b4872d0cb62de2bb9c6b92ecb0a24196973310b2466c9cb56ef8d722d5c29596ef17ea5dcc5fd95132ec9) (q (ReplayFast.packedGroup 6 0x300a5adc6510ca62aa257bcca1195a171c6534963aae2554a39ec6a10d3a1444312873c8b331b242cc460784f617b434145998cc61b9c2cc443f887e2fd4303853917a5181e303843f17ea258c6048bd308a630143318607088e59c24b1cbc317c210fc5fa9251180e2bdc42c916912c5181e21f8bf503562f8421f8bf50a3e1afc2af8811101e49d43a0871d15ee181c31a8c07180a45e46048663249e2faca138b5a833b03f40ce52518a3e1afc27486d326fd2f0e21f81ab17e910fe8ca8beb087e14fc5e9443fa32a2fac21f8bc326221244086925116b54656bf2843f97c2565c42c916910c21f848ca9345087e2f4a542c0832645258e8b28b5a887f12241fc8be1087e30242a195230da21b4c60384f52dce4f7c26891a32b7244ba21fc3e9091253ec927971d180a192c5428963089a027c21f96f2a68b2fac5e9853f150a4d149f657f58c9e150436e872aafe70f5c1db519597ea2f84acb88630e8a149c0d58bf5232a2f4aa10c5352841465629c9194ab63020c0a151fb84f65cf22ccc63f0bda56c497c85990cf647ec38951e18a8647829f6cbeb27da2d6aadac3e32b695fc677e817d1fe55fbe2809154afdb114c31a85592fd7216c38e57e9896e44fabf3c6d30e552bde28f94c9270a18d45fe8c050bda4f0c57b49658f6e565a4b1d7e509ea301c4b294fb1812158c5f084f309ee13744b1496589ea301c5f0856309e613dc26e964b178630144b2896318112596377873517a61894542809f089a45c499a8ef092c71b4c35c896312ca565c42f8859101645a437c85c30d0a30142db834d15095f96b258bc2afc70fc48b857e1842207040f757df8fc21112ab2c1fb2ac95f7628686b0afb7042c08286eb29715f6609680f2841f0f0c107575bacc64ab49c2573b8c825f3ab99c57b2eb55b3e35f9732a7f71b0c9fd56ab82b25aaaa26c6dd2d9d4b7696e944ca83f1b0ca0f571f8db65ceaacbc6bf2e3d4b9e36192e6a9270f94a4941bf837e565aafec6c12bf957b602395ecab0f00b4ac357d78c8219f2bc8c5c719d14eaebc893aaafab5e44bd357d38c765eba7b6cf6d20de3cb40b38e16a9f30a24a7c92c8afa3186c30f927da4fa1cd2b7bc6250a21546e34e88fa88ef0f8423b478b844e1e2ca0651ad8dda5bda1f7c46b085610bca4c83ef2b8a546a8d5c1ab027614e441991ad23555f3e2358680af9b1a8498857a980e65ea2719d47b1c655f2e0e081f6af931a7439a57c78cc659c2be2c32d0f695f0e10b8370967b172c2e38b3caf8306ac2b057bf90b25ef68cd97bb865a5e9a25ec03f007612f2bdcc33d06255ede28d971caf475e8c9c257b58ba25e92bd5c6b92f555ece29c80b708c15ec609c81e4ab9f09ec19b939103b653a4b07883f045e573cb3857af870e5802bd6c5db0b395e8e2e397a2af570cb4b99885923365e9ab00c44b2c01476e29c91daaf5301ac23c57a785120cf49cb57a58ca2114c336521d8676298a3efc3e90fbd1e3e33285bd2dee077c1d08269088648743c757a3a6260bc2bd0d3852a1a59420e1c6ef0d62136c8e6812b03855166a2c86fca5930a24964579f844e0c2a924c63724915e7609c8518a6eb4dd42ac5461909a212c3a0916928c15e6e2238558a9e7165ca7994e8af2b056c787578fa30658fabc2c32d2ecd5dee04f81011cdd5dd63309670adab0cb4b6a57738c4a10b2bb2c65d044e20ea9aac6b726a95d8e29b8558aebf116457f573f8cb614dc8bc57358c8609ec316862507ee094ca359670ae4f1adc31d8588ae3706c48de56f98c8651b2b6bd1832f1d51b613d824d2c1e093ca369670adab1b6435a87a2ad9f196c29e873292b3466cb1f47a385120cfca37871f0f462562b59c61f0c4a19f2b15c06d00d60c12120c56f2b9215c211ac235048218bab0dc3f70135540e0a98e18a99f0d441b6545386a20da2a17c46b0d0520c62bc88310f2150662f286f10cc20ebc2dd535988d615c2409c34b10254c3698192152e7e009a983c22d2a054bde37884d4a4df1e743f64815813e150c76c41d58a4e2f02004c1d50012205419383390d7249bc1a78a6f16ae089c2959177027618d41878b9f0f720cdc33187ef15c2493c07796b3171d49be40a83332f3920560ea8009102a0d3c5ab8a6f044e0ce435c91ef865a5ccc09d9306902b07545d186d300120ce435c979d14de1974396886b0e8214ac9e1871d270a2b8431a8b9b045a20545cf51778a564d626e2c2eb283132ceb8d924e973b14c4288495790161ae42bb895692b351bc9b447a390b2184c8cd91ee8eeb5d8cb6744958b5e136a154c0eb05850756154849500121ae437a8775069e2b1429581d519ba5c9c31a86cd05220cc438e886124e25d8466c8b330a0232e4b3484e102023fb20eac0090eea0d3c24a82a90db20ce43d181d5197204044ac8b3905d60a14a1787ec92b30cc4b0d481584f653a23d1c49500120d3c56286d90672189c3308cd903ce205459c82eb050a1fb43d182e0902b1b34148833122ed0756154863f091212540048775069e287c154857b2e4e1b34148833124824bdc0f28531027e597c0ea477580120ce435c88150eea256435c8a8117ee14acb9a886124e25d845fa8665249e2e745e74959827614acbbd47ed8d7237123bac009102a0aa419c8663249e25643f682270d720cb43ba926e8fdb) (ReplayFast.packedGroup 6 0x30169888ac28f1f114c328853903aa1b34365869d013e0d041138c050b861e3c4b14c058c725e9441b874129ad20be22994c910b620ba3fec28902021b943fe41a5820206923ebcacb0fae1b2c61581d50aee1acc62e8ab3175a4e345f24bad8a5a2eb2068c0d108f1300690596c297fb0cdc12647d78a562b2c34e8c0103aa1b3436586b30d421cd49bc861b0c4e18942fd8519266a2ff43eb8c49153217149f647d78c720e1cb6187d70fb21f24430941f0e4a071c19394e497fb1a7439c833903aa18e436586b3154e45dc5fe4c0183aa18e456586cb0d661a7462685271802218440e87d919060fa439a87390c36189c19c8ad322ee4c5419a8c0a9803149c9c281d497fb1ce41a78bd695971b2c6588cf303aa14ac9c288630e8a2b2c66f8c87178714e4229926095971a8498886cb1962075462883870a4e33cc319959710c21f64b618c8695430d048bb485d8a4e4b9c95687248f474e1442c919b10c2206c9388639154e31fc9858227065a1714188866f0d26096c90945cfa3061d049fe830e83ab1b2c36681d517521b340ea86cb15961b2c0ea86cd0b9e3004113833b19461acc8f745cf8d9a075436585cf271a33aa2e7c1d50d9a1b2c565834719461acc34f922f10d61d04acb8c430a5627c438e8ce70c1a59743308c79288a338a15ec6df0f4507560ea86cd057a32945c38aaf245e21ac3a096d517be0d2432e86d90d66315c2e793690e3a5a8c09c81632bc5173e2a1809f06921834305863510ba1f8c65081e7088e5dd464f42bd97ea07543668aaf17be089c5c3951b194218d435997c483ab0af40ea85ce93171b4c4c4c65d2ea9075636682bd03aa21648b486d313122a8419c898b07f62a0a550c6d30e5a196c550498b8d9a4dfa4c4c6cd0cba10e4917872d06720fec5ac41d583aa0cd45e141d5ab2e075436686b317860fecb518bfd13162624295871d0c6218d4604866118812ff636682bd17860754359869f2cba592c330852b0e3a18d465e881301412f4e2a18b7a97871b34350959726222f4a15ec1d526f20af254ac3d904361812518c635299120361f88518857b1b343598a9506720af4004851f09d22b340d58bc30aba28c44064bc38a7231ea518c7710f0e0024274851f17561b642ae8811101e31ec40587410cbe027c37e94c903461834a2042bd8d424c4435986cd03aa2f0c198852b180a218440d87d9152a2ff418e8c450c7a0af430d866119d231ec1f49249089a09aca18840a857b1a8c3668bc306622ff462292410c7a1acc0ea852b180a218440d8acd152a28c451786cb0d3a302415e8643088e33a460b86530ce209aca35824c857b1b3462286b303aa14ac6028861103659c46748c750579305ea3d81d72ce50af63668bc317fa04fc35981d5066214ac602885f101628bc34e8c17057a51ec0eb83710b8216f40d9971a98eb09ac9248c7a982f1a8c5e1924117561b6435986a10d3a093404d806b018e04141b882e72d1a1bf4a838cc098130c7493294e503a24862602d597188a1c74318863519d2198413d97ce97fb1b34b518bc2952b1b3454a83fb18052a563668307178526ae2979667231110e632e822706860cb48ee96ce84c700fc01e971e84b300ac01784aa83ab096454a81d50d9a098cb518b7b013e150cbc5426384b22a5432e86d308720ce4396886b0e82565c43792710d9a2ff40f3976104c6310440989ab19792ff661f8813197626aeb2585cfa68a0022131c25908720ce40ea8331152a1974369872d10d61d04acb852b0cba1b4c396886b0e8221bc938878d0d9a1acc38e860d04d2098c057885d18ea09ac33487912e3e170c2e7868304ea1e4c4d389a91356305ca46965708d211bc0878ce084b307541988259152a1b343598ce51756079c2958beb19d25a8c116864304f6093c63d933523662f4604f8eb288730fec0eac259152a1b340ea8ce517fa1b4c32e8343158e1cb20eac259152a1b3435986d50872300c0ea80090a3e13a46038bd128c21bf4173833718112f4636696f283ab096436684391806301454a96f30d9a1acc350973f0a3607548c48bd1266a4db2b9fd115245614bc31e8bc088731b3421c8259178510e654a834308715bce1a48b58a3c709ac8fc4c0584b21b345e18c05001213a428f8339152a1b3435986d30cba1cb4a30886b0dfa1d0417394c928ce18d419396cf18132ffc13d837117a2069cb9f4c058672096436686a1180a300c21f922910d61d04acb93111781301636697ab174a09643668bc3067210e6563922884b31a7439a86cd0d96198c2fd864b0c4a2a5435986a1271a30148f18c090c6a1c7443092710af21b542e5915d17d648240f3825916f620ec21c85a6aae315742ac811f01765612aa9d38d087d508e1a7942326f954361988320a84f4c4cacb53ed813e3bfa9cfc519266a3bfa54ac6cd152a2b343668a712f562a0c5fac34f06624e7a563c86b0e825b3a54acbf500121b3456386cd0d422a542a18aa0a6ff5eac5384a95a4b621ac3a0959726222a525fac6cd17ea2b349a2c53b264706ac92851798f6e519a5fac6cd17ea2b1a604cba52f5610fa5fac6b30a3e13a460386cd0d3a2fd2603c6d50c6a172ca8a4c0597fe5eac5d34bf594e22b24bd592bf069e2a0a5f5c6350b52543438e4be1acce14c25e9cbc12f562daa5e1cbab2f56))))) (q (q (q (ReplayFast.packedGroup 6 0xac43508ce10a76002498885430da62a34b7d8988913f06740ea82b10d42338429d80092622150c36985110a364e1442c916913122a340ce86d303aa0ac435085110a364e1442c91691312217c3f788610fb22074670853b0012146431c93110a861acc1c38e5925ce507c2eb85d9005a49ac44f92af080a18443968339068a0fec53d52afa55e02a404980b10f024c946ee526b89da03b4255526589c2478e1c3959726c64e228eec5c729fd463e0ef91e2a2ef327c1794e59ad7e377e956959699c70d24bb64c7b98f648ba670c2b10a760ac4670854318a9338615886a12622067436981d50a862a74608898910d61d04296938499532f74b6a8b8499471744b5d4c9f8bb20814b31467f8c821a7c34e866125723e64bf0867e98f74844b284c4598224ec462a4c0589d20022395c49927090ac60ce81d50c720ac436986b30e5614ac9f8472b85620754b7d819d0da61cac32d865d069629a22e9c6611f2a16ec0ef85d2975f190c6044acb978a592c5f6482d8cb6197453d47c38d421a7426842b183aa067436982b1065a2eba158c19d03aa2b2c60283270f860ac45f147c38c725d7432785d110de21ac40e881b0e825384b31866d0cde4e141c083fd038e111c135851b17765224af942b195961f0c5ee8c05064e0ac40d98bcb14fa02944164c0583aa18e4359964d16a52ebe972885922d20d143974acb959606740ea86390f861b4c359833107f608b419c872f10de20746028aad114e3114558963d0c86595c12982b1175e075c0d884712b19311632794112cb219245474c0583aa067436983fb06721cbc435874125ca5a8c09c87c3180a058c29695e318213016b51813907f60ce40ce81630da63014af18b74980b197436995e310e63154b258c529803193c32e8ab08f8714943e18acb833a1b4c0ea86b30c724fc41a6834b14d51f0e991819c8ba70e84b12419d833a174c29d86cb0ba6067429281d5270a21648b49165281629d23d1c53b28150b063db8730833b30043e186cb0ba62b2c6438859066e0674321827b27062b5c3b886270cc2583c1298cf10582075ca3881f3176e079c1a38539013e3a9c72c814f0f4530063e186cb03aa18e42e98cb1159621843ec851f190e5ebc62888590d3e2b5c8cd965d181e0cb49648bb695971f0c36585d31962075454cc63929910c3e1a0830e8f4706ac0d045d38d961f0c2e98cb103aa1e8c62883870a4e067431c86b30c8609ec19b8c05103e1f2464387db10be0fa42068725065a023c6228c0e8f471b2c3e185d319be0674320846b04f60cdcb3886830f4618943308ddf13cf14bc21245d38ba6279c0ce846b0d9609ec19b96710d061e8c31286611bbe14bcaf949e78d96279a2e9c6cb0ba6279e5658ac3245e2e822e9cacb15320cdc0ce86cb13c6279c321827b056206cc0d88c5d28da174c2a181d715664bb49508077195217943414a9983aa1b2c54c886118024e12622c22d04a50ac636686cb0d421a7c34e864304f652941b882b105f60bf43d1960f254211c433e96d30c012a665658c45153131d653a833f1511311635981d5033a2074602c64304f60cdcba74b7181921e0254cc6cb15322dc432e86df06921ccc2a18c1c980314ac2968c2a975f09eca0487a2971714ac64d4acb90d61d040ea938525ca14ac36586a118ba0cb42968be518562acc1fd96652f011f5e11687d68ffb1cc4397861324d51f5e32196a3066a53923e1d51b03391ebe30086828f47190cb0786808eff1dfc3d84783865a0cfc9d542dfa8ba13020cec19d0d960b7c656864f0f061e8cb3286cb17ca075431c89e313ce1acc396936910d60c9c3a093850a36457c09c81631566578c62e47a38f06067436582df195a1accbc28b8a8d270cb409d93690d264d6a3c1c19d0d960b7c2e9c34d15650b7e2e9819d0d961a843c182df262214ec63842df8f06067436586b305be30743d1834d154d1e8e293864f244e2dfa3c7c34b2ed91e0e0ce85430ba517562fd915c8ba70754b77819d05be193c365885922d21cac36f86dd172e067416f864f10b245a439586df0e620ce492d86cb0d461a741a285d306624904bc3831f2a8a2ebc49b86272a85174e3658b5e862718cc29383871802565a16fc6cb19060c4c42c916905bd0c4eb7781d485bf067436593dd176507ae3278730833b1b2c0ce81eb18e25f343eb41eb833a075431c8acb0d96317464181eb05be0fec5eb42df8d96075431c8c5d03d61acc09d851f270a218c3a281ab284231a4a3992770c961e8a0f5c6b306720d3c5eb9177154d06be24184df0ff9067636581af0fae1a849888cdb15a614e40d5809f0d9632b43eb86a12622336c28f81d50d3a4e1442c88630ee21d14a10855d198e1374bf184d5027206720d7c1af03aa18e43eb86cb0d4207ac5f2931117f214e422994c9231e218a0f5cbf5159506be3c786cb15a631143c787d70d961a84602865103aa18e42bb86cb053a14e428f8453105e5324430885f10b2218c40d87a723361d1433897a50abe17542e285d3035e06b453a87e1067a0a2413887930f5e1f0c3c182f903d60c4c41d817707d60ea422141eb85120cf430b8229088207ac0be82de988b1e3c3658ab28f1f1f5c56586cb0d42311463a878f2622326a63ac1d5189318e41a086b322ed31161a081d50c721b2c35991771959) (ReplayFast.packedGroup 6 0x4e14430881d0b0e0e0c27788070f6645dcbd08ab485db1c0429181bb05620bb40b8819d0d662e3436c86fb05ce112455a444f865a4faa224c1bb05622e3462f89ef13d605c436686cb0d46027c1a3844906a20cc40428ef11dfe11c4239961f0bce0dc40d88076889344349108edc85db06ec1588c5f03760ac425685230a8a27b44f48171033a1acc224844f05da06ec15884ed03391fe6359855a85db1be437d8123099a0bb45c64523856206ec64e85230896317a3f2c6d725ad148e0ea86b3056206ec64e92b310c21f6429183f90c721a843f2840b07ce2e723f2c2b1037605c464e85230e020fe43f285310ff11f5e3eb8be68ff343048ad867922991f96047819d02e2075435982b1037632749598861103a5c9c0e3826b17f91cae3288ca28e030ac40dd819d195e075431c86b318be194465188370b571d042adc52d240113b636c8b8c894309ec341449987b20ed2101c5210356156a0ddc1d52dde12840ce81bb0db21fe40ce81bb0db2080c32882b11701080e0ce8861103605c40ea863904065e9400481bb0db216ac42f880b236a0ac4b258b98840706740dd86d90d2216ac0b8885f101646d43f788611036207415881d5053a1acc39584ed127a18e4337866d017a598c1018587070a00b415c92b10fca117c27484990e0113b627696dd0e011cae158819d0a3e0024b258c6a893318e4337866d017a598c1018a410b0d06ee2d581d50c7205c43598861103a161c1c29663033a217c405881b05620a7424c86f90df6124c64f93bb03761cac42592090df213b460291b512ae592c5064a41aba21ec48bb49578cda02f4016928e9097212c395c19d10be202c35981710df230142d591b509420ac4395484b85622d6a3fcc2b117691caeb258cc88b57075431c81710d66218440e8587070a598c42f880b103649c415c84a10562067414e8c4f0516312c36a864d24264cfc37c89570cde19b416781fb09da02f4ac344a182e2075415c81d50c7212840b882b1033a1acc1458c4b0daa16ac40b884b10b21caa3e1c6d50a3e5e8a2d5c7f5033a0ac4250828b18961b540ea863902e21acc3fc8c370a564e14430885f103a202c2c3933f0df2137424987c327760e842d582cf16e51fe6a8c8c1e862304ec18844a1833a29041c0899b180a00240ea87f90c5a19040b886b30c720aa428f94c910c61d1425084472f8129060b8819d03aa1acc52080090c72516ca644a418ff218b4313864108d614bc21582372e75128621284a10851279e36a95108ff31fe40b8819d03aa1accbe682a9980a002431c94c90a3e218442f881d0fde202cb3182f10e02071c34882e7055212924cdc64113351fe63fc86b303aa05c43208639064e4b94430881d0b0e0e044cdc46b13330fc44f347f983aa18e40b886b3064e4b94430881d0b0e0e14b31802d10c61d1442f880b0d3e0ac40ce829d0012301428f82f10e021b5436c8c9f1f3219845208c810a7255c2250c6270c82090cb1342b99bbe4b9a0b8c19d03aa174415884a102e2313c65785270c72565c43087d9190a5ebc15c8008894305c40ea8639033a171c15884a1189632ac29387f919b2532443087d92f5e32023fcc1d5033a171c15884a1190207540ce85c7056205c42508c4b057232aa33fd7ab170116ee60483fa894319842e184058c864aea15fc27b291248120b8c6a1262207540ce85c7056205c466c81ab033a075415885c702e232ac31c82bf19b2301428f94c910c61d142ae853919010afe0ce81d50ba20ac42e3817119de190465583f10d66592c235852f198a10942708483070214ac25087ef2e5505c60ea8639033a17442e182b10d421a740b885bb0cc2321465782bf26223374602851f2992218c3a285390ab90dde5da97ab18190afe0ce81d50ba20ac434e85c302e216ec33097cd035633720b8c19d03aa174415886a1057e32bc0b881ab262200220b8c6a107e25e740ce81d50ba20ac415f8caf176a5eac6068a4b07e21a8c0b8832724821924b51822d07f62b5409f905706723214b2d809f2d123324241853f27b21fe40d04171833a07542e882b1195e14ac5268a4907f218e42ec85d70d661a8439288630e8a1db4988816f02e2337460280ed0aba5ecc2b042bf8b8619fc15881d5088e11ac15f8c9d18be14e4292840524c10afe0ea8639033a0024602851f2992218c3a297c08573149c1f481d5070e0fe431c819d270a5ae4932886110be20743ec87ef25ce4cc420696e30b860ddc0ea819d25ce0e1c1fc86cd0d661a844cc899b22561bdc86982b9057e43a40b28f62933713742b284ab02b241721bbc2b10d9a1a842dc8377073a0e7c8f8869d0f863324aea8cc4933344b42dc8377073e44fc28b806f086a4c9477d4995a626562a145c2b1113e30b40ce828b17925eac5b9489f8cca5f22147cc1118422d941478a8e8fe32ef439ed7ab16cd0a2e14582b10fe2146c1a7873c8fe314ac616428bad460ac444f8a9b07f630b40ce81d50d662dcc36c8995132e26644cd829d175e313c2e8865324125e349c2826f04da0a2c430885f103a202ca70966326aa0e143f84baf862a19845d7489f869e49da202c85b27090ac60ce81d50c72338415885430da6227c30f83e70c4a49ac1c385272b2e39644308859103a1f648b492e7080a26242e184470cf62a92935c19d03aa)) (q (ReplayFast.packedGroup 6 0x33449c292e502c6578c63842b18a5a068466d863707f60ce419a822d069e2b0c5d08cdf0cba5db491786bd10de334440d94f2851701f401341a18342286c3218335142e0a2c15841a18cc6337c3308cd70db631c456196a30272150c04f940f10de49c45d081e703421e42145c3fb2d46286c50b966683530cd414541a18cba503c43792710b5a0f142e188710eee0d3450c8a151c02068410581a9191a484c2cb8cd085a3301466f84df19950afe0b882910ef65482154c171058a0e9c165428d8b822a542de428b82e20a443bd82b083ab1bb433291ad1c6616f20ddd2692f3d067608087e682e30aa40dd86a102e24c440ce828d00120754359829d0a6a0a2a0b8c2bf113e05c215fc19d051a06ec27081d523c605c434e88fb033a0a340dd84e10d66306460d852b180d0aa60ce828d0376138424186d702e2075435986a10d3a0a741548009057e478c29f82d124ea202c25c86f926aa0e842e191ad11f64c4462342d183aa0a34359863910be4daa154c5330517120c36b84e10c722a6428f93bb10c2217c431881d0fde49d4405874505da096425e84bb236a5a342ec82d12ae106ee0ce81d5051a13b40048a9910be202c3598c0503761b6437c85c326aa5eac43087e10f1a1f0c154838502e21a74a1194fb087e19948d685bd068e0e840ef83eb17a906ee0ea819d051a13b40048a9910c2206c31c82a902e20a2c0dd94fb16a25ed4050428b870a0d040ea819d051a13b400487c30c720aa41c281710d660bbc09c94fb2fc6028472c828a89db0a3427681d518920e12276c1d5033a0a341c282a902e253ec34e942326f213b472c87350c4a1a848ca85ab26222d3a2d5d30f2f4113b605097ab087e55dc56543eb8cbe027c29c962285530aa4a8d817085530a340ce81bb055213b45ca42a9851a06740ea86b30ba20fac19b82a887d7067414681d51cb25f343f84385851a05c40ce869d070a4afc1f58a6d2f560d3c53f43eba9f605c21c2c38507d62ae2276d7ab17d90fae1468171033a07541f580090f860a3c5674451af5602821f5c171051a06740ea86a126f22b3c2e382b926222a5a145c28b16d90e160ea819d051a39642e88633070a114400483eb153111461468171033a1a8434e931114ce508cbd58a78870b07540ce828d1cb21144350838488a306740ea85d1051a05c40048a990f86217caf8880b05e21b649278b7687db00f4ab24385a6222a32177c51f26150bb61c285d70b0d0a3e332924e851b13b4228819d07da0bbc0b881d50d961a7c146866316ea29ac9278539044e197c04f850117060bb4271828f1dea43147cc428d88a20a345c444ed88a206ec5a9445182e206ec14683ed033a0bbc365845117c6198c927850109da2f6a228c6b303aa05c414683ed033a0bbc31c86cb08a22a7462d82270cc61ed492783270a02314c271810104f65d02228c28d07da11448d58ab088a305c41f6819d05de1b2c331924f0a02114455584ed89c6522c0d5906c88a31acc0ea817107da1a7495f8339051218e4113832d0a4a5e4a1f6c17105de0a34a8d8c9887d7481cbd2428d833a07542e882ef0c7215dc14e845109da19442d5886110b2207440d919b29c2598cbd2866f005e2724556826d044e20ec1f583ed065a0a3418845aba8020752276c19d03aa1744177863909da0fe462a8a9d188a1164329950a8a472074b3144ed98220fc435085110a3607540ce85d1270a218440e9663038e05c434e84ed0d661a7413592090c961cd2276c3372c1e1cd2228c19d03aa1744177863903761acc5ee84512f4a2f2a228c5d1107220dc40587410fca4acc9c28bdb2e622eea177c1710d3a23ec0ce869d02e20bbc5588a9d037629f40ea86390d661a849888a8f0e721cac19c832d027614b42e7883685df075431c81bb0d661a841778bcb06824c446088449827614b498542ef82e21a7417783390e710bbe04f869d02e206ec0ce81d50d9a1b2c35082ef17c6174439a93790c4a17ec9cf4383a6f21752177c69d02e21cd431281d50c721acc35085110a32146c09c930a85db15dc31d87df25510afe36b83a50cae4772158c5bb2d4506ee5fa817183760ac45c682b103762ad40ce81d5056206ec350817105da30b4177838325ca218440e9663038e21648cd92710d3e4b24b288be719560cc433082be870727bc4f58327065a2f9c1fd827b156a2e34b2b81c72cc6205c3e487f510be59449c28cab0a4a19844d58c9c85df06ec15882ed185a05c40ea8383064e0cb45f38649045a0fecb518ab505de20e441b87c90e82598c9c281c702c6093c1ae932727ee317a177c1bb05620e0c1968be707f606745c686d9156a5924b518139067208b41768c2d0c920c9c65781d50c7227b44f481710d6619bc336826b04da09bc12781c72cc6537440b87c9103a0bbc3b8885f10a6317c9c286f908a6114404f8163099a14fc0d0438383aa05c415881bb25ca218440e9663038e18e442c919b10360bb4616869f07e22e3455a8caf2c924b243378be7066e4814135960e85db1acc17685ab10990bb60ce817103aa1fe4430881d2e4e071c42c919b03760ac435982ed19261b5c37d82e70e020fe45c6810107065e9c5f383311f92552c1614383865a1f5a176c5230a8a075415881bb0c7205c40ce829d0d6612b41768cab0daa4cfc37c81230a5a) (q (ReplayFast.packedGroup 6 0x302631086270cf9301e0b8877b26092ff61f1857297f3002464e4bf597ea40140aa8e1897eb052c0b08e0a973b2e7479781611be12e760ae8b9c97b70f84950850a97670f849424bafa4b64844b8f4ba1801206825cec1671c312cde83891530aae4532522cd0d1a6e05646b845558aaa154c8a4496b980a1bf24aec63d0d6a172ca859200928b17dc2fc807690cf2cdc4ae88672c9625124a7d14b1dee10d489e494592aa219c4a78b3712ba14bc2958945008e252c8ac97e9148925160238b3712ba252c2b1896b173a255429e897714ce251421f83a5227d2e7659b895d2c96219a4b5cb3712ba158c8ac89458a56253a433c94b10ce25ac4a2805b00c2113423c914f008e01045cacef1171710f489b4b538d6a301a433cb5310ce25da5a9c94516a6252c2a18041008e252c5b6d14f228210d477e4b53966e25744a5856310ce25dc2a1852d22b1219e023894b14ce53ec21f886712a92d2629f9140966f151402e80470086018459b848909b61bac2854b378a8a2b4e02e80610a052b2e3778489148d2b0e722902b029a3dba555c65b2fcd2a362e2843e94cf199437696d2948b011c02080431fba3f9421a8e7894830cbc2dd4a15865e4f0c3d082ac844700d4ad442078c8e074cb2141c9942a088c0e48a41040e2912523c043008e136a4abc9b7136a009a103c95701420d2c2a1964b18b6306c35f852b0c7a081c58a8291166648ac63e42078d7e081a4abc0a102e2150c58a854318b6150cb258c1b065e0a14359854305de218442f881d0f3a1fb4a15895705ce13d4364944725ce31da522c1c90a76150c6374a41844628540e48a1b8a82150c63341c983922866664853f190907260e48cdd0a723212243c6390d9233a20e4d64b189e072465780a102e22d2c177885f0f3a218440e832f0d660a143f6942b12ae0b9c27a87190d92170c9738ce8890b1aa4b3c41c9ac96313c0508caf0d7e07245a58207865e0bbc142885f0f3a1fb4a15895705ce1baca7b41c9995e592c6278a4b149e0cc414893df232e2ccc3958ad529d633bcabb81db19d1024e1c39364812303bc17788630eda05cc048809302de217c3f78861103a1afc31e838710ba507c9b284ab040e0f440e48485090e04848db4a15844630342a18bd483ab1b240ea4775ad2a191c2ee94ec83ab17740ea4223942a2f5429f8bed0dde12249bc924f0c4a45c4b568775076a01cc1eb8222942b0d3c50a8a1786664e7250aca150a7e2f5250ad51317d928361a695e293db12c425a8ff2935718b4310976886cf58ac1b347df85225432395c72b1096302c5d98ad319e626ac3ef49c9869a445a395c84b0e56302a4d5c7ab0a4232b24abc7ab0a72320a28ec51d2fa5227e92a966d04d1069614481a48eeb1bbc244877490972b4c64187ab23562eca3d5c7ab03411fe63c682688baf19742eb47f1a8064d423efd22f10d61d049c293c319ce0ac45a447ab8f5614bc626863d277a146c3ef8c0b065a1c9442c919b2f4e2eca3efc7df19e61cae1a7872a8fbf1eac2978bb3277a32b4626851b148e29141168333232e04e43ef8b49070a0cbc17780ef050a217c4318f530f3a1db4156817302de071c0478185049a4c9c72d47df8f562914523852f189a32b45d98333232e18f40b894eb038e076c67393fb102e45a49ee8c828f870d1409d87d68f571eac67987c3269a32b23ebc32d22f91f0e2a18c828f571eac64186250e6a5c749bc86a7198e33b41bd851317660e9491a87b58a7e04047ef47abacbe479428a8cc726f2320c67683bb074a2b4c64193350a7e437a119c0a3264a08ca3b8c1771db11cae93b8ced0e761ce4569864b0d521b443778bb31906331c0f384b9104620a48c187470f561cac3a18c0a8e570cec14491f925920b8413583272c751c0614386c12f2513b636e85410e650b9608082e489731b8425c41a1958606845fc832d02760c3c3df886509d91b3693496ce8d975bac28c469782e2122437796ed22e11a5635387348d1f1b8ca7c46898aee5ca232bc5770c72487c972461590b21c8a207c6950d121a3c34b8614861f089c1874407881e182c20345d98afa15ec30045d7a4da175c34691848baf1cb4343926c8bab0cfca9245bb8c6a1c7a2d5c6df29f913b60d08bf92d9e326a25ec221060912ee0b894e68973195c8fb43eb8db654721d3c6c726cd0e1607c955128710bb633192388343068459b832f17421b041768cdb06660e14bb38cdf069e54ec56180a72ede31c2176c2ed19a215ec1d38cdf0cc647f4b2e83332e690e9e1768cd10af631c45d081a1166e0d2c32d93dd10de21ac3c6874105de30ecb2e86611586335c04f81e704d218345c5935085df14b431e935085db0ccc5d083a719be0bbc61d863b03422cdc29682ed26a10e9e177834f0e861aa4a8f8ba103422cdc1978c3b19b631c423a844d21c20e161a38ac285df160c0d08b371436285c64d80ef05de1a8c35486ad24f25b145d09205070a337ca8f866519b6335c2fd832f0b8a3d521c2c64b0dbe068459b86c50c720cbc1a5936885df068459b8c9b0d8a08b418f834f19be2e8431c832f0a561c94176c85922d24f7463842b1866a5e0a0d0c3fb0342336c31a82b118760ce4b518139066a08b450d8a17028204fc1f8920f240a0d3c3258ac31742337c36f952510de21ac40d874129e6) (ReplayFast.packedGroup 6 0x188c315861d109a2d1c33e86811816093e10d824e909b15f41408bb10af62eac5db85c72e66368c1ab8281176e3124311861d0cd2331c3408c0b03f22134193857b17561adc2be8bb10b8e24e449e81e31b2236546b88dc10172047c31c92e510c220742c383c90e9d2136193857d05022ec436a857b17561adc2e384dd0df221343a092e498930a04623c1e3188e09ec5214c4784f62d1e2be8bb10af62eac6258bb694871a942bd857d0d3e311c3894959862a56c23afc6350c7233a2140c75f064e0a042bd8acd0d7a18e419b833314c62a2c923963e8f8f256442c475f85021d7c3e381e30d5a1a7c5a38d3d1486553c1634a439486298a5a3c1e31b2615f42c082d7168d290e2be858114862d1e0fb8d809487078c6c9829d0af6160416b8d3d14860414038812503ba3482521c29d03c6364c2bd857d0b0215fc06b8d21252a07746cf80750b4a0ed46cc47c78f8e0a045214ad1865e0cb457e4a43865e298a3e3c28111921a7c0f186ad058a071c31581d70f8e559c192832d15151f1e2bd857d04d609ec5668ad51aee18e464f969b2cc51d7e2be8ad1050315f42c081f71b161d7c14081e7066615f452181e30c561ab41b883250cee1f1c6c6825d1a251f1e0f186ad0afa1a7c1978b47058a075cab3475f8502078c352862b0d5a15f434f8a8d1486079c638835506ba0c943e3875f19e21c4c13d8c488f8f364c6af815b2ade1f1c693475f8afa1ab4315832503c61a7c16b82eb168e4e54aa787c71a7a34e40af8cf685031d7c2be858103ee0a046c54c718d5a1d0a3afc75f051215f42bd8c71064e5e7c3dd87bf24e221943c892e519c931c60f1830728a61a7c35281e318e21c4c38a83e50afa15ec13d893098e315f45468cf12f5631da546c57d0b0207dc6c5475f8afa16040fb8d8b0d4a1a7c0f185c30e2615f467897ab19050a0621f81e71515078e0f18dcb1b06078c311862b0c3a2a34140875f1b060b9c31586ad0afa09ac1ac831f04f633bc5da8c0d0dc6196419d966e85031d7c6c18d75026e078c31186ad0c3a1a7c638821d19360bfc3bd8d3b0cf60a041f088c900ed326e10e8d75026e0c1456a861d1aea078c311867b050201641f088c9235131c630e8d8303c6188c3158a8d8af6160433e8d3b06020bfcabd475f98e20bfc64d85810af60c040ee8d830c561ab42be875f06b20c7c6c3832b151a300a6c3cda11b07078c6e58ca506a60d7c0f18ce71aee35e66c58f551b4535de2bd857d15a22b542e28acc9aeb078c352869f0e2235dc6ba4cf199e22edc0f38ad69aef078c30e8623257535d66e58d3b98e215ec2be872b2f2233ba66fccdf07a20f3c6d84cdf9b6a36fa66cc57b0afe370a655c6390d7a57ac9c24ca58afa1604aa64ca38a4a14ac64e4c838af615f46518ca4948724fc52181e71191293615b8d46947f372c6d285851af923fe3618cde83c715f40f18ddf0e1e15ec51f934107c633641b0857283c7078c6ef82ff252a1d7e315861d049d078e51f8a2b18fa08843af91611bbe0bfc94a8d770af615f49a088ff07c60ef466c870f0dea16040f985c30c561ab41ac836506be0c7c52681e31b0636040fd832f05b3487457e41fb95d60cac5b041e38d5a18ac18f857b0afa00f40f18bab17622bac5b086330d7a0a1c1958d751b3207ec64141e38af615f46558ce51682078c31a86c105b132ae35e86331956078c16c4cab8d5a18ac18f857d168e10fc1958d9706762b4216cc03d0aea146c32686e305b2169c6d38da91af23594411812101761d049a8956485b3079c356862b063e0b64545832b14c50b6601e8d9705b2320a526c57b0afa33bc5268ce9176a2d2c9d78c0d0d8a0cac31c8d811b32078c6414a3f9bbe1c3c30e8a3f19560c0c14094c499571a94355857d0086011c52184d71386497c5074c779956079c5c64a3f9bbe1c3c2be8581044207cc63b8a3f0afa010c49f8a4311924f3c0f38a0f1b0e34ec25a8d84947f377c17f85f719b2188c30e868108e615f42c0822103e646fc8d4893b147e231c4f581e72dc2348a66ccddf0e1e15f42c0822103e615ec72c82ff0606336471983e32682396c7008fdd1b4538064638e009fbb15ec2be83e3268219e47aac25b1b21396e2be8581044207cc6c54cd98d5a15f466c8ac51746079c6c1833b0e862fea72ccddf0c56187417f835906a64a541274ce184421a942bd857d0d3e4d0494b8ce09c67377c17f92950e1e18ac30e906306c20d941274e01919246e4a954ddf8afa15ec2fd82211816188cb384d9d96e630b462897ab1791366e1f28cea99a33344679c159028e3472676c221181533ae10f85d899cf188c30e928899c3188c30e868099bf18e442e4cdba38e34da4cac9950df5335e10a81f299a34b6c68f4cc78c46187433e4cc58d4a1a7c38a4cad841202e413a43b78afa15fc26483b6994732ac2e38cb0993715ec2be8c9a993f194c3268ad099372d042e28b469907366c6ce85450aea358428d80bb02421c94ae9885f095e5ada640cd7d1b2a0a8c69b4c7d8af615f4037806d0bfd31de2be857f093131c62be8c710ba217146784c718af615f4b408cea98df19ac6c84c4d88560e72625c5c72e6531262be857b0bf61a9434f8371188f1c541f28930988b0f942ff4c3bab3a306e1f0847c97f32fe40d04c19acf632ba605c3e30bb1)))) (q (q (ReplayFast.packedGroup 6 0x31c612e8270989b50fc0b8959e90631b8c418480d8c7653d23f4c80d0a611eae3d59123086a44723d5c43d086e446a2dcc07b0702336a232d6d515e1118609681b488bf15f42bf95f6813b0f14921407b9b4a58d46d2857b0afe571403d8c4d08be01ec638820108c2313404e8ca51a46056467f445f88be08fc6528d7e88c301ec626954708bf32946a7407b989a027403d845f025e51dc6aa81752a9e350222fc07b1b4a11842bd857f1a5e0e742108c8b1a0d01ee03d8da50af615fc22f839d1b4a118466c809d0aae10846458d0488bf027403d8557189a36942308cd90af615fcaae955f025e327c0a38d0480f736942bd857f0f5636942308cd9013a01ec2308da519b2337c6268c7119ee117c67e809d02420b9c6808cd50b72343402b87e9028e119469596a51aa1119666c8465025e51dc6ae44659a5a347423284350cd6343c9938d2499ab33546d24d0188c236942bd857f1916557c686445f99fa027409082e71b4a33642bd857f238a0e7403984212ac216e402b87e908be34140a38159193d16e6015802d005216e467a4cfd994a346203dc0a91a2a558403d95be99ef33dc6d24c7199fa31c46854cfd9b4a33542304c4d9b4a11842bd857f189a33f4aaf8d0a99fb36942308c4d0d4a1a7c38b809d19b215ec2bf839d0842341c6828d010dee155c29781a0989b3134638c09d1b4a05640a38d3518e2356a626c09d1b4a31340ac81471a4e31c46a64c4d989a0274352869f0e2e36942308c8b19fa34bc8e2807328ee051c6aa4cfd9b4a1bdc0d0857b0afe14bc1ce4c9f9a5a51dc6a94c4d813a36942308cd9189a5574645c1590139313604e8da508c233648e2807328ee051caba44619b4a327c230480988de31f22e4c22122c116e667e95471a0111866d2857b0afe18742308629189911866d28d21238a01842bd85b90b92027401b880908c2322c6ab81451a61322e0a5815d1a39118635586a50516135c2308c8b0a56371a230cd291a3605742304d299b7605746974c8b8d4a1a7c645871119213486690947724ad3486af38da48b9317246d24d19807e00f46c2446188c236aa68ac0bb1a2933c664b85c7192933be0048b1c98ef15f46bd8cf1049e17445a147ab87f20e7204ec09d1ae236946778c772c6a1a94355857b0afe0e742dc842109a236bc6db8dc11b9210cc3d54c779a3203046c78c7698df31bc6e54c778c3a18a463b4cf18afa34a46bd4a8d951a0682677cc9f1b4918ce31994e2998f1a942bd857d0d3e11ac2b485fb26821c5263bc42b18ed11866dd84b51a850e6624184a8813b369431486ab07320274663846099ab15ec2bf955e88c3352c01c86a50af615fc34f8cfb005233440aa80ab02a658d46b58d611ad2336467b8a4d20be359c6b2839d2b8a357c38b843507f235bc09186f708c102761cc8da50af615fc66a92572c6a336467b8cf1013a57146778d211b42054c6864d218d4a1a7c52683630e2a344e9a3872b01d3372c6378db6813b369404e80370d4a1aac356869f1a2603a403091c49a2750d467b96350d4a1aac2684cf78af616e2678cda524ae33646a98d51086a33c48e247ab8962152c3d54cf19aa23694b1a8d550d4a1aac037807319e213446ac84b10f5533c62a281b499df188c30e867a99ab36941cc86290d56331e63b84210a2d326e35286ab0d5a1a7c3654c778af615fc1ce4399873231dc3558da50c52326c2884c778c521aac2888da50afa33642d88c771897312c6d984351b5931de6d296350afa16c435586a509a2319443e8cd90f5636dc6e4854b1b811eae6d28cd92c6a146c3d5487d98ee21f23d5c62b0d5a18743d5832d064e2f3418f835d04a531de63b84b1096634fa63bcda9096e3502632c12728351eae311857b0c3a15f46318c650c721af43928861103a161c2e185c50b8e19ec97e87aa873331dc6d286a50d5615f46b68d1f0732359c2d884371aca58d46b4906309a212c42b98c60993715ec2bf807d08424e6cadf428b8086037c14543998af615fc1ed8cd9073235ac20c8c9a993f0f6c8e24c9b82ce33ea641c0cf18ff04d40da4c79818e06d22e4c57b0afe5712230c57b0afa31fc63c85c50b92118263bcda518e303648e2807301e9312e21b843d1b4d0ede1eb83b69893010c02384d6988f0b744474bb187c255a25a3c41d0a612a362bd857d19a9217606081b4851716042bf803105151dfe19b929483970bd43bf81ca85031ab434f823d058e55aa127c5c70b8a1caa0f1c1e31b2a0a0412782d31519213633792070b750a06623824f067215f42c081f71af229da127c28118922134127832703c61a9434f87150e2615f45d8893b127e15ec5d586230c3a18e435e8b470d0217e47038ba310ba2dcc62588230e822e3428f872490bb1a9434f81e30e2615ec5d586bd0c72170c42e8b8c9897170c49f846f17025314a8c84fb17312d1e2bd828117561af431c8c49109a093c19386a50d3e078c389871507ca170c37a857d127224f430e857f176a17fc0fc8b47189631c45d18b8d2b8a21744cc8b7298e336446ca8d711b6e02e408f845d23ad312e2be8bb10c9a15ec5d586390b86111ca8592e4968f0a04624884d049e0d5c6d1424f8d4a1a7c0f187130e2a0f9449f857b0c5618742be8371026a2d1c12785fe968f188c30e8681019e5312426cc490502) (ReplayFast.packedGroup 6 0x89c1f386568627024c9bc83130c02024c9bc8497806a00dc03380691a02191c301859c86270c4c4d78601136a018c03483f908f2019c2ff89a90b8a3472189c601062622ec226806300d20fe423c809300224de41da84971716453a24bc00b00c6028c7784313892e0c4c19c809f00c601a430083f908f2024c00580a30062004401b9277076a1eac1ff8ddb0866375a189c3130c02125c31e882729a225a404f80930016018c051834f006200dc76783ff1ba9125e300806300d20fe423c800b01465762189c06300d218041fc84790016028c01a844d0626027c750431380663dbc41382a321aa209c15290f100620d84722815920d1024e413860100b20194031806700d2231c52589c10ca61b0431a8313143a11f42298093132e0fa4959886110365e9433888f7092e294c4ba8d01044e1a24943409380b218d44638653006200d401b842f0a365dfc430881b0ce209ac3248092862701644f5852b00b2180452589c111b621844f5881b11e623dc529858511c201641898d01145d161602c86011496270403180690b0a265c23c844d2299161602c86011496270446d8861103623cc47b8a5300ca018c01a803700ce01a46939287225a161484148f380b218d44638653006200dc33688f3088e1134217899691ef016401a80370b861744b668a2e91e7016431a88c70ca619b422688e18a5e265a46dc0590c02292c41388d18d82290224bc26b006200d424b48cd8c6a5c92452c63511130ceca68483d8dc659ba413c88900b22414031800b001e019c05188db26f207cc479809f119a079c759470180d200449bc83b500ca003427a95288c0334c447b83330c0220f447b832700b200d401b8701124e24dc49d890b0c7e2e842ce94fb050e246c49585c3124215e4a2f47018e02348402c863f2092546c67b4701918625bc51492c9253634e2300c601104e223441e88f700b225d41138639064e00c401a864304f6094445283410e01229602c851b0a5a26ac4cb4827904e224c46197ab1149171e02c88c70b86171cb5a88b6904f20f402c860112ea18e441394d08c03160c03380690c8609ec95e93790c0120f60188035119a34c447e883d11a25eac47049dd801e019c0f796b4909725a4425892f2f5627724f1c9cf1a291eae3d58ee11dc610cc76f49cf8ba2171c51a497f829a403a488c17123211fb619585d681275b4421440598fda024c4bf805912222294449888d067e27c2488c7ed00b218d4488891512152446049897f00b2193c018803506922444b16826b064e09324bfc6b30d7e1af469289ce9223024c02c86350c9e00c401b922f069221bcbb6881b0a365a1433847ed812617560188035045a0ccca9e409399c60d3404980590fda175448889372e1e565a2eac0930baa27c402c47ed8126175402c864f12fe246c29692268bab1ad435f89e28127175469a8d2f0a5a34bc3f686c100b218d401a977f24565db442c892b123645a47939203124e1a440494d2f80b225fc4888d2d8d7e27c2671c0590c9e226445286bf0a4e338c913888c99c70d2c44645d580b2338c44c88a51126565c42c91690ba9338e02c8d2d129a4bac48586bf19c534b602c8d298c6a245619685d68fdb016446688e10d7e5e222ebc3430bad17562ea888c892f0ccc12640599a5a34a4018803500b20c9c41f4059892e34bc48a865d0fda016431e93690dbe246a697c6c111c124563f6805911121b04321863d006200d441e827b25e2224c1288287044a14b4bc947ed892e245202cc4970fda34b44bf8059122b00c401a88a5068620f44a640598c8600d401b80590c7222944e7859d1a5e170c4eb922910de49c43c8891a80b3238401880350d82016448a886b0e821c7438f851b064e5abc96e40598da60162696c49713b90166321805913c51fb63f68d29866e23da2ebc2270bad23de0188035107d1fb60198035066e24bc16182ff1a59125e3f688f71a62125a5d0c63f1a5d2456b88872d0cb6227224bc031006a223449b865d0da6125c3968343107a242a24bc937006200dc43588710e821d14acb89110c8224544cd83f11742301424b84290a6e5e6a47bc7ed125d235e1a1940c8fdb235c45d8d290e565b54917896910da34d43ce87ed11ed34a646b88bb245e21ac3a095972dde34a269cc035006e18fc2ce8d2f0b861e4451d48d791ae34c446196d5112600c401a883c9a6b00cc01a817106624642697c035006e5eb246bcd311a5e48bc43587412b2e21c43a28031006e34b446b88fd07e219044cd842925ba2e8460288db088e146cbb14d2fa45e21ac8c18349281a34bc698c64300b134be01880351a5e20f44b74d2fa4de21b2696c171006600c401a8d2d2daa0cdc8c8883f12d134b601880350e560cdc41f4d2b850a343a694ca271322349e3648d25806a00dc32285a09a0300d401b8d009a47051c0a28df09a43273c49397ab12c1347601880371a37394489883ff22a1346629b8aaa9a2b172c51149958d6a0a9415189949a1f15dc94f4d0b8c6a1c8a683c19103123e72682ce9d031a399a299c6350a653406364938e99ff00cc01a92c699fb379479281471e2d20be37794628a6714cc4174cf7927627ac52997ab12e9337e1da84da99b300d401b864520921674364860299ab509c8da4ca58c6a48aa64fc5410a86268a645c3330285)) (q (ReplayFast.packedGroup 6 0x2e0058bb29477002c6704a3580162f6a4a2c00b12891a5e00586968b33002c2cc468580161a12517c00b17c128a6005930c944f002c8cb4a238016598250ec00b2d11280e00591ae93fb002c90d49f980164a824f8c00b252527ae005960693c7002cb0249dd80164a0a4ebc00b2bd9273e00591a49383002ca9549b58016485a4d7c00b260526ae00593429353002c8b1492d801624b24cbc00b1eb1265600591049323002c703498f801649ea4bac00b250125be005915e92d3002c90c4961801648522fec00b0bf9256e00591bc804f002c0134077801601da4a9c17106ae0d741ad96372302231c16186a9052a4f543898135043617dc32189532b42050a4a9c00b00b6031cb5694d8925f079c497494d83fa0824849494980521d3a4a1c253045e08b40a1493b98ea0d241a18b5e926f1af497149338da650da497c4b924225132495c4f50ad51b162bb86c5050a2102493c6ab0d4e1a844fc46138c1a184c160871c891f123c24483ba924324cc0ca81831f3d069619e81a4835f14d40d7491b8d7e47ba485c34727e912ae09a84aa8caf0a1c32b49058522301a242c6af09090fb601683ec91fb002465442318d7e2a82044c089046123de1f18cc691e7049c0da48e18d6a2faa347c33b0d1d236e3278b5a918f05c49ca48c382e24e1a162c17105890b2e0b882ca858f05c416346cf82e21b3a45dc17128f922de13d83332cad0fbe32083ee916718949f748af804a59fa455c1712cd12276256948a902b0d3440a48998d8e50aa449c6c122fd223623894848f8300bc3e0484b8a564d9241fc00b07ca087c94c483d907a414c839819b1d3d20f641e911703063bf241ec187030a3b72413c32d2e711dee43980a0861f04ec18747019fe23bec0be90708dff05dc73c468983fa4cf46384673811e04e419781ab27024f0a338c0470086122437584d68243048408f86fc8c03011c02184892c1910d67ef84351fcd1756023804120ce3a7421a90608b8f4c441f8927f0c92472a118c00b0462580a164c1710591167e2f392ce8b3b002c8d44585801656d2255d23f0a11128eb198672892f037c40c44938d6a1b049254313a2063b5c21a9108812700ac0148de080d304c4626406780165c0ca6640659eae056471840638c9208bc04b825080b311642268bce806f12ac34584a2806b002c03b9283043e1c4a019c63f0bda585a018c00b00864aaa008cdbd085900362f2867a8017002c006828302e20cdc3bd400f8c36189c12a400d80660cb4019803105ce004402c92e510be2164405919b001a4cfc01a800f26f224ea007c03300224b9442c919b001a217c405803105ce019c00781ef0d7a4b2436c85c70df500d645b92c91255003600688c3259224da019c033006a4e1400840358126242c006896f0db2224c02c897500620b9c033800f03de004435e86390aee218442f881d24e2202c94e9651087e5ad42e185870dfe124c4a64033812614ac4a64031801600d401992c48023024c005803700224e444b04011801601640328063006600c40078035006e019c034831327224a1c19b801103de249c161883f04d60cec17382ff2ca6289cb5a8653107a288a189c00b006e4e4445940939a6a002a008c00b066e5292006ccff0017024c4138033006a16140069277092e1674189800b116e18d400888c30daa3de44ca90868b3b00d401b859f2c8e1672005c497001e019c049800d24ee07cc2ea800a892f024c00692770c02019c03484970bfd175688c826121590c4e049800d24ee161430089e3002228ec2e28a28802300349f2809280170034005806301463b6c00780670126003493b81f30016018c0518827006600d47588ea31cc6096c15282a31d6e3b2c1af8ec0801b003403380650126004418285d5069e002c03180a3104e0c4c4a4935712dd0c4e2c28635001a17544448826801b019c032809300220c1441385d5050a0034082834f0672161400580630146230ca6f88930c6a0bac195935b1d8606247de4011904e1754142809300ca0034082834f06721614005806301461804034868908fa004444e88af11261b0431a845306563fa49ad81891de10046049834f0b0a0c4c4138011119a250a008c01100c601a4300868908fa024c01880372966493a32bc6c10cad004603480930baa0d3c19c8585001e00441d996310ce11a262ea809300ca0034082834f067216149bc87010ce201a400883b506261804033889d113222dc4558d27074a040445985ff1fc119c64138285062619c421f89d7131e27f4a0684831a4e1b943dc8d0f144519c60f386e30ca6209c14286c1114a25244a689530906566a2eac093069e1614413888d119a242a2c2c6010b0a19c449745858c0216142ea8a270126170c4ee89cf27ca1caa338c6011176024c2c285c313ba28d40f386e30baa289c31c800f001600340088957104e0ce41a78969044e10eca0645858c021754513863906262644007800b001a00444ab809300ce01a42c29379076a17fc51a86712c96280a338c8270d8200cc01880352a320e944118e411ece42043a082a502ce1c922c2c6010baa289c007800b001a00444ab88bb0cbe018c034847d0b09195e195895a8bab0c4c30089910126019c0348d2719b249dc1a7884a8b0b00dc01883130c02264445d88270baa19244b484290656) (q (ReplayFast.packedGroup 6 0xe62206c6c90bda50bc919897509fe2a82203c879080e2d6c4d94407a44a21ac3a0959713390e66295977e809b00040b681ed009a150c1cc892527ba21b44e686db0d7e014c32a86db005a00ac3ce88250b4e170c38c82e705fe18cc475439987420e944fb82db89ea12a2029c02f0056137427a89f70906479c9f384a6809b07b4000804d074a14f4906805312321b2432a86db10de49c42d385c310ee21ac3a0886d24ea1fbc35f84832d92479cacb931f0a36137448783950b31014e0f68001009a0e9436d920d10da14f45d78051114649d424180532dd10966173871880a70b6c2604051869224ba026c04d00a2271426e802f0056549c43687ef0a5600da028c04d00a20bfc38c891f0b86549c43792710f2222a2028c04d00a60144500405390fe2d6a028c04d11ce549c027c86b0e822342026c4f50ce213d4001c6eb27be1b2438a87110be60c0c1808077135600bc03d8029005615cc0658df101b64cea000c1ed0732281c001800114a1000e2bc94fb2a2626e449a88c10e560ce41a781e70c6a25b411393f3000500064f08a0700021fbc42f95970007592c4c940018d7e195436d8a070a8a0004026804f00a60144b2589930c7a149c900922b04b2218442c84f10fb249c48b48807100a2ecc3c280030b5a26241a581e8873307b44f089b9074a26e41cc87ef10be565c4c9852f0b8e2d221ccc6bf005e00ac3ea416d83da05b431d84670d7a163440f87f3080e0e644f044078c76163440f87f30fb6205c3fa86bd0a8a00a401789e10a4e10342038bb30c22118a254c6eb2a09119e0b681ed08ce18ec2c6881f0fb61f2442f87f3102e1fd435e8545005200bc25c840d080e2ecc3088463138a4f7c17788de88c70134027805300a200bc0158259095213c434888050fa2000c23185c50b4d12e628d8527138a13d437591e52a0a58cc2b544678d7a18ec2c6881f0fe60e6448c81ed08ce1af431d858d103e1fcc1cc881722d227a432a84a18a82469a1ccc02f00560e62233c63b0b1a207c3ed88170fea1af401686e708ce244c44d957911f626ca233cbb30972149c45181e712310e66293839882db1284017802b0c721af42c6881f0fe605b42c5846709ba129c240931088cf18e42c6852f102e1fd43c984670ad51f5629583988f27160c3c987d50b3257ec98847d583da21d4441964110ed1e4e2358575036606c44e080190736266a319c2850555166618183011356280c2ba458b8c72163440b852f0fea07b4451858b13b6590448c458b88d6592c4e2856b08d621ec27f84fd0d0a170ca8c899c82db18e42c687c910be207c3f986bd02da25f428d802f00560e644c293df26a223520b6c8970c7216343e4885f103e1fcc3b686bd12fa05b4295858a861f0cb4187458b84b213742b7416d805200ac0d3897d0a5608c40b69351128204e4b5188d48943264c0f686390b1a205c3fa88c1126a1e442e1824f08d61282204c02d00560cacbab43e7a55a1632132c6c1050e28520f6c8b5135a00b4017802b013e0f9c51c86b50812190c13d85990c6628f40f685431556284c437886d08d6207434185c30b1628844cd964b13aa1644b6f89fa83db0d3433489ad013e197c000804d00a23464437878d0faa0894116826504d210fc13a96d503da1e4a3eac6b5005a00bc8b38525087e32ac499833314822882319c6630faa59c22ccc3e7147222d44d6898d0b32284c9d8925d276916664c6863d135a10241f38a390d6a22d42cc8a3d0da6150c1a6852d27e116664c6863d135a5f1c5d08b8b24161c72204c3e71472166451986350d6a22d44d6809f110210244c686330fab4884014802f1dca10646ee4409935a027c32f8029005e0fa420487d50fb21f744308441240214fc28d971d13f518ce4d688b50cbe28cc1f38a39005e22043198a210c8e18d435a8837142614e429297eb24c122064d68447089a114c4c68a130c9220de29788368b3328cc31a86b5116a26b451e86d30a860d3452993f087cf22d44d6809f11021664519899707ce111c226898d0c92222451e86670a860fc4297978b131d222632486e717b6146c41bc8b5135a027cb78964b28e227ec41ac53f1df90f9e016802f07ce28845298caa87cf28cc31a89ad116a197c1f385c30cda20dc41a874122d2222451e8543069a07aa444d3e5069e2754b67843e87cf191c5198635116a26b404f859711e224a44448347087e0ccc1f3834f23263b74886953726490f9e45a8347135a027c017807b147a199c2a186df23920f9c3f14997946622d44d6809f1426114c01489971c8a51c47784997805200bc9108ee514aa37722ccc9ad013e220413d89970c1618e451085ed16b616643418929142628f422386df069214e43f14997932e284c5f08859299227524cbc881005a00bc5ad899714952f868b489ad14261e8c51e8663125254048d5843e97b722d45ed8be109b210fa5f0c029005604ecaaa830e97b70cbc196955311e12ece014802f1ea12e86296898c932f146c4d688810c8609ec5ad8a210b1a207c3ed8ba10bf22e2cb3886250a5a26342158099128a06c44cb4b8b805200bc223846b17152e86014802f0d0650bc2238b8ba54a26325adc27b006617b40ec8683132227e4550c3030e31294e29589d48b1b00b401786bd0b19292e6558a20948309eca74832f11e1) (ReplayFast.packedGroup 6 0x23ae09a95b6840323ac100820b03fa4252100c8eb2112080485748eb83fe0834104908c91cf425c0fe90b091bf0a84152907891b308440f742f3ab660bca001c6dd0005211e465815f108d0b8617581e705c123560a781531bc1232e7fb8cfc91170ffc445840182ea05ec73d43ff87fe222c68243ff9cfe3dec0cb900287fb232c1ff8e4d07fa38ea1ffc3ff080244b2465d1271c8a100c8a648c596da10dc2198eea918325fc71243df83ce14fc1d283de8b6317ec1ec85b12ced22d617f836a916341c40b58e188b3741c40a88f2e84ff166c23884731322167413f836e8b0b04cc0678584915315ec323862e8b57466c8b48289067e16aa159c1710565228e9e6922e8f5318b4313927c87bf027c32f9255113e1ea430b97de8017010400540f1822a035415080f0846b10843c041f1837a07c402283df0b2a08d44b094da91371d6c27b89ce912f52e4a8b4891826a140a10ad47b042a107a446c0a105d61caa445c1771a0d22267868f2902fa397a420c3a510821fdc8f3488781fa210c0ba817d1d0d22167f982d521b9220e0a581451ee52206143828915d521fe36f86db0dba2e4a43dcf2f1e4205d47894879a05621de0a28f6e90eb0d0ca65485b808a085403b4311835604ecaab831090630a1441848378a7206acb7e48258ca619443268aa2904705940af8f2c903f528c8a748179582113454f48079c5e3d4c0ac904a8fa30d143e84805a1ce3d4c24e90f28feb057c70547eb9dfa06547f947db80b2505c5fb405980b22efc2298bb88fab403c815866b206d1f465d1833d17f51ed637587b48f93153c2a691488f6b5c1c38847a186960d3452b479b868e0d041a68b608f272a2c1a58a6485c31b7c17042598b8609623b5c5390a6a31aa3aac53b11dd1bf61df874e8d6f01d403885028d23196c399944d055a1b7c5c9463f96c20a1457e463b869a2962319c53b03d5184683d90c705463d3a2e3c34522f91636175858c8b5b06cc0d885ad128a13f42b486848b5b06cc0d889c1128a11c4a96459b88e611c42ce87190cf20dba2ccc4892e2d157e2af885b0e4512be36b88251016501c2d384af0df1163635c896a8b131adc3e4880b0b121bec0e382e70589162e0f78213042a1c4a293d22303dd13c603993988973086c11082c889534ad460144a78caa193c9f044a187be0de41cd42d985b20cfc1a48a588917087410c824c883f0b1414981ee80ff01fc20f4467805202d4921412181761bf437c81212515104e30f8625082601fcadd44638af61b24358440d86622412204c6472c2d101e37485dd07cf1b2438942ad8caa4ba2155c029005a00bc0158f391bc610847994265869e4b820f6c34f27a654020b9c00106660c9c016802b04ca0cdc0b988cf0d8207b49a8885f0f3a0aac15641ed83da00a431c863512be0f9c4b34173866e0c9c09d817287cf181c95a85ed082a101a0b9c029005605cc3b587690ede1e748cd886507ce4ffc8b688ca84cb0cdc298826487cf1b04204426584ca0c9c206805307cd10360f68029005a101c206824721051036014802d005e38742ca8e38880f191c364918d0b3616c48d982471c7a38842d28e4a87cf257c47586c105de1e842044265805a00ac46a826512810aae1428908844b17b42cb41f59bfa391c25a8e4282db01f40a140dbaf5215b2029c63907ce24da026d51924224832001c541020248b42504001800205b4001804d03da07d40298a2d0d92036c95b8a0a81b724e411286e30af227a424180da844b0a142cb890281b71afc017802b0eaa1e643f582ab263a129a029c1ed005e01ec01586e700a61b24388871309ba13f427a82ff27460ee406d82251152247c1a381e708c60d3c79e4225805608944ce88a312320e940f38f3e844b1b842bc802f00561afc24184a70fd61d541128913050a2362112c02b074a3da2029c407134e22c44e689f70d7e120c37083a50a7e014c9ed871911d60b9c49282852c3907d602681ed0b8607d4516840713ee08944e6440791624f7ca8988eb124a0d3c452895e844b1afc4d386e1074a546429f805310464f6c3cd88eb27ca10241a7895e83eb17d42038939137e170c0f6864d0cd200bc462866703ea027c1a381e70f22099c414826b0e8e09a43238225044e25cc8fe83332912094c2ca94711d550aae016802b05ce0bfc48186c10555101e2f986c903da00bc03d840707721b9c36485c30c6a4f941a7840d2752119c454889b11160e943da44678c6a119c24583a5128e08c44ce448b92a208c44e24467805e01ec034802d005e00ac79a85951ebd118e48f88e7114a254206dc0db2d1510369f2834f06721b9c9ed871505ce0d6c2b785730a36488423384631226103446c44678056222c44388910d820a14195942c88c7027c39f891f11ce10361429272880f1b9c233404d805e01ec02686e7080e103436485f30bda26cc45c809f08c6119e27a848b200e5f6a231c9b303da00a41dc8a01074a14fc71f94711dd1101e3738407081b23ec51244078dce07b436487110e2613fc27e84f527520c049d183b9080e4ad431f8663111a19ea203c9b31172028496c8a00809b28b44428b5b1491000e000816d009a269c2038879081a150400189a0881b13d42a089a0880f07b40b68001009a269c36d8879080e25e420689b3244a21ac3a0899d0d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5262084c3dd026e140c18095a32b42050ca9840a78cd24c244c9891f021223ac9f28353069e4c24313861b0dce09441f3801f2d5a029c20043e7ad2e520c1f3491f8c4a186c62684290ac6284a055c91f0155284e3e78c1a82131b9c09581090046038c0708cfc91d7189430d8a530f9e23ac5094a538aca15a4a4c4993a7ca294cac78993264e0d7469dc35519c33384b548f9099c333840af815b121e3732670ce8f1f76201a5adc15f02b637c24c9d3e514a6563c9bc89c126121b9c37a86691a760d3c99a8d3d1a7e350427e84ff0002034c05b96ad0a1a5ac44a380d30c4e186c33482511a0e086c5ad4947924a1bd45a4894720aa1c3c42d89931cd6338408991d69a8314c469e4d3f8ac611d269ecd3b173928067b68d3d2c5e06045004d3d9a7a06140c0815d1ca534f66f981672d4d0f161e583c5223d34ee9f293090c4e186c1ab82529a731594288411f8232047c7a64d35887a3bb2698cef10322453a693cf8b030240d2529ca531a4e159427f93090c4a1464248810910f534be8198f75029a3932529c5311a4d26fe4df8f1b14a63ffa4dfc9bf14a6051c6f549bf937e3ca2693d3090c4a1452687c1591a1d285650a903e9a4b48ec03b4d21843a235268ed045209934561ee842e9a1f37dc0be8dd89227244c83a4d07974205642844d059692244c4b5866b12a134060b18f5699ff05a48264cfd88c65a5a67cc2d71fc533ce679836a99ef0ccc19b9336973b2e74b7f4cf5852e009a679c24306dd0f7e1a383de99cb01f418b814292a325448344ce396f2027c5374ce1a08e3e7c16b903c99b300644ca4ca98cd6449a2cdcca90b363dd40a58f2099a319ac77f4bb3828a056c80c48878222046c7de487796921f5443b8145110d247e05c891e9677166c59d8bb29953166c0a2815d2065166e2cd900490f721ec65492d2998f05340a78e30995719241294ca990f6051463ac1591c1531c67fa8fb30cd63fa2635c66b2231313630d9772987f0b7416b90d0980f0bfc1624beb9de240ac0c48fe897c3556c4964bdba1f240cc0a98e4c976743e40a49032806b032401a4baf96921f540ba893310f219ac7fa49fb93f640147cf818b20a52e867128e510cd639124fdc9fb204a05fc7c549fb82f24c62284c9fb1e8913c6278850893f73de43358f6e93431f544d089fb02f219ac8864b8b86be290a4c7c171056e1c4a490d14d218219ac8ad48ed91da263c0bb81751ce110061ff840112412896334857d0af6311407449219d1605f47c5440182ee1002424cb9d1091221e7a2866b1ef121e6490900e908721e483446ff944a221c37f88429093212483848778faa21dc5a44b5b80ee568c2ff80170536118a2f5c5eb00ed2d268dd9042967b40c40ba8fee967705740b1814b1e2d2a8e7cd81951d3527ee4fd902302ea3f4a550d02703023e021f9c42f07ba10bc00f83f3271529de97d851894a705140ac8e0494a31874314842494971874314842c94930f744cc4a4193d60b1a4d3c3c1134e57440be8ede924b00ec4924a3d87ba5a42516c075145928e6037806b0a0d28ce1f28603145b01c42834a25910e3e12510cf4902b2389a50ace2302b23d0a509cc1b085121264248f1d028e37b246ac1370609232e79481651c25211e42388cb11aa37fc78a492382b6057c6f54905920a18d449187229417334467d8cf319ea051467c4a078c8e59da500cdf902b23c3a4fdc17902fe3e2212ac61d0c5609524fbcf372072056470d49e98c3a18ac12949e1abe6026a4edc61f2759275630d9744939b276c4e689d51bc205ac79549db93b6057c0ad81631bd9276e716815d02c237924eac1692d5638524e6ce0f2d563c924b3c5d10b9630fa089c11312cd271609594ba93830f5c1dc49bf829a384a4dcc5770af233924d9cfb5218e0b748484239849208e24d6c669167a174459d49aba036442c0c88ed2933700ac01780291bd12636ae0947f131902de05b899a924b00fc49249a787820f1c7eb496792ce3c0c08a8f22934326840bc81751f612686805817f1ef92676334971908a65d7a05bc0b9016d266e05b80bd016a384a016c02b005a00a46f14997932e432c7e582d72139265e4cb8fb905a63eb24cbc2d505ba424a4afc95f1d2d264e10481fd207526462bf92ca92ff00ec4bf498f9d0605f47bf498580762612089c119022526362c086b0930b00fc01e8faa92ff00f401c8e6892f30114108807692e725cc7d082a51f6925ce15082a31f4525ae8218eb902fa3eca490d04302ea3eca2abc54f0aae42f240fc9211dba414c0be8fd48f931f2440f411d8236047486b4903841a240a482c9050341259e08d811902223e3a4b0c33d14ed25064a09151078a44da4a0c3cf0782450a05bc0b7016602ec71140b79c1a02dc81f40ab92823a340558e0c925f222c497495f9f2e065c83349519de205f47f44113823e044c78249058b965cda478c90511e2394a4a3ce8d1f1a065c8204941816602b46e9484d8c6a1ad44264939943a0dfa49ac1151e2524ce815906902ea3fa2497ce551e2a05f478048178cd254fc40b8a9292531064ac843d3808e0f4c03b4925807239ca48fc0af016a374248cc0d50205244e7fa817d1dfd243e0c2817d1e2124260be8dfa920b05f40c18f08813b00fc04e490387a255b2478c17f1cb923be32386c92319) (ReplayFast.packedGroup 6 0x520499b48818d6a48223b5c53b0ed518fe440863e82e71bd40b94aa18c6a5e92529c111296924660728ce48d2f044448c45f58d4e01a20eccacb0d2d02462fa81d880a7014c0484a3383b6305a344c03d0d11227e1a3889e8ba71bc42e94693868a1a4a510c1312b31072e10281ca94031b04a16495d8c9a25724b5c4f90cd2280423a949d12d5285e18a836e942b0cdca1f4a0189f219a4a4e89511401284e81e8faf02fa3aca500c6eb00d22e724fbc34d068a1e4a4e2cc6b2219269e386898493271ac4a408ce4930b13ecbed47cda0ca1f3482e496bac6a292a4b3c6c90bea1c4a4afc21b038925461f0894d819e11f24a0c69d2e0923f60d088fd17f124ee0628c1a92630f5c1da4925a26232a485c491fa5f61452489c3e50e06141a476cff1222a062c81948c5a29e525486148b3a09641bc0b48f2c91073d4c0b18f728b0724ec2c18c0f06762eda2c1c93b15ad09064b38240829751c40a540bb8b0602ec05c90ba8b07410405e90668297160c441814b02c23822441d00302aa385a069c0d31a491f063e088832006054479648839106057478f47c1a0623dcc0a2906e8b073924818814720dd102618d835083b3076420444f1803a0704434446d88da2cf40bd81811f0911b68008f9b031a41ba0bac175200a3e7c0c690728833031499241759a4e05d40bd8ff288232fd48388e4d028e40ca120d2c1188500b6016954b082209048d083c084831044120802d2c6e14042b2835d24cd1046120802d026257243349379146610448d0954b175d1046120802d026219a49bc8a332b9203a428085652c6e01a4353851287ff59dc2fd42ab9a6a44ca120d3090c461b9c034802c81a30bfc1b840b7819e15a460d40b19a6240aa016d3a901a20ffc2369379005a03441ff841d016e108ca3889c108420fe428d82410cd24f941aa8359022639ac208823f0556244c106895105663474058854f02b63dda208c3e50e1224c411f85a0816324944a8894101610ffe01680b701921e0412083c181861002068c0d1005a02dc12080c30782104445986ff125e05741ff43c1848213c446240d189e202dc120866901a2231212bc185030239f205bc241005a19a42c18257016e51c49bc86691466341212bc8ed07c200b42c1824107824de433489c128e211e44b583f914661064208891305661d5c41e820b01721f04425831504ad23b62c18241118923aea388d04918b15c428040b7883a02da459c45d04ad222e5a4850902ba24823e0c6ff125e222c1ff88ed02322a8424f87c08b0700b437394712612188c9f282410cd213c445985831a0a1c24a40816d06361434a6048b3883a34fa2c1c02d28e2090420044f1a612189401693e5069e145412bc07d2bde050a120c24106ba4f94255835d0e721a9c39d86251a7109062788257005a12ac2b2824100fa11740a183f12bdd0906334825726f228ccad384ab0aca0902278c257005a031c3c0809b095602044594257918a4c24312861b0cd200b42c193e506ae031c09a81b50aca1094278960f2906086c00c825689e3231409a802d018e06d43348583261218942b293e50dce0d6c30d842526f21bd400083f9138251c427848c5805a4c2431280c7026a1e040da88b38aca1452278c92509fa151428487131282221c03c86c909e20e6c0fc8cd8911323145ca8b6c81632314b4780bb01623a7a425c84b1a023cba425c15d19fd1d5e77d86b79fe2065c8ac45ff83a616822c1c3e10ad25272278c8c52d1e02c405e8eb88783528406585708483142449081510fa900b61e08241005a11b6297850088bb0d3c50b43e78d3a1ce21e0c241005a2e7409a95a71a2a141a120d3a904820f040618d3b103d0f061208135019a0f042b281b4878309041ae81cc84834de401686690a0228e451980a50782090405b8d0484830904b728570878300b4280866926f228ccad3856506f32e84284816712410ace7cf9073032e3a7a149ceb92186066c85b41cd8e721cec35396f681a30f84068406580ca413205bc3e10ac613c2053cd071691025696a8d2318ea3c82016c0a705fe00b203ccfe9229e065c778402d814e05c401686e726f219a4161871304360f940ed85fe805b1b9c9848623014e19a4236891f05fe073416486af26221b9c9848623014e19a49f28171138a11b448f937905fe0734164829303ee0a5435788eb02261c4c1aa81ed07ba0fe414e89c10dea1adc3e78c1b116617fc05287e90b06050c03c802d012a257a016c0b7130a00b40898e6b1112231417c87b1248611741e0884b16f10736159837907cd025637a8a1513ee28844a682f90f5a1d5c3be8095039a387a4a3cdfd02b23c4a236d3e506aa11b2444c20503fe41da425ccf9214511b605381712612188c9f286e70cd20bfc0f683570e264ea41f2846d266a5204b5681432d62004c42584ff140234fc069807703f2034c4cd80a702e24ea49bc89c1124a02ac08986e70e260f9414e86f51cd6251c17c87b12486269c6878888909714c45ce446da7ca4ea41ab887a814f029c9f2835906aa19a49848993123e189c373846d082a597c1f3953c88db029c9f2835906aa0d3c33493091326247c31286270dce52642978ad32a7a0f9c00f80252d5a17f2084c6351095029e33493091326247c1ee88eb014e0dc409b850327ca0d3c084846d0a5e)) (q (ReplayFast.packedGroup 6 0x2b321c3cc3d11fe334a01bcbc915fa0bbc077885f0fde00dc1c083870951080e193820317ce327462f8539035604eca258ab48407137419384f909f60e3437580691946112c22b8683088e11bc8f584c504062ce458c883714c5080e1018a1f158a167403b865712ce18e466942038d7e0a1c09e880f01de0c44554853904050c46143831088af1bac1c6806909f61c241d3801300b6287c483805718fe03bc3e2444b92ee2fec57e8bd9074e03bc0d5868308de47ac0528e5715150e9e32185ed128a11bc04c96712966189cac182508623089c188438d86660e9c225833701db13e401f84dd287e03b42438be281db14c4193852b0a3a069c23f83610aba5c8429586bf0a621f347ba90c1057a453486d88f911ea2c1c076845b08ae0e3228ec52b0a621f2c35f8f75057a4ca2225c531007e0c9c6518caf189e1afc31e872510c21f646278caf19ba1bac0348475190a580428e844b070233a47b5939118310e9e1998337074d15762ae8be2890f459c64c43a7890e00fc19384dd074e1e64591879d17c51e6621381a70d7e15743cc80ef02761e7a3e6d46710c61db407787c7af6205ba2aecbf728ce218c3a281c90ab90e9e243943f007e0c9c3e583a716461e7636082bd17110e9e01f8487287e1f2c19386bf074e1e6615e8ae6874f00fc243852b287e1f2c1938287074e0dbc173879d173e03bc44c833f14021e6430696288f3b0a1ca33885f0f3a22621d3c353067200fca1f87cb0dd60c9c3e683a70e261b2466787c7126d0e9e26e8327007e50fc3e583390f9a03bc14387092c7e1ee43df87ef0f3a219401b83a7126e0e040e3938f199d1f36143946710b2466cbd8830c8f972f8c5fb8af901de06ac79747c5835604ec78a4487866600fc3758c0d02760cdc6578ca3064e30645a58487034e1e7e143816f0ed21dbc8cd88650fe1121e143832709ba1f2c243836f05ce1c3444c8a010f3e18e43f98ce9006e0e04b65448786a61f1424387128f970a1c66e870f06de1f1430683108f8b0ce43e39350898b0ce4262836e8b7b17b4b088944898b167443388c9067624fa1fcc9471f3d0ede2de8cde823f0b547a6403f823e00fc99381e4823f00fc1aa8363103e04ac0f081e4823318d4aff8d0a817306447494067867a0d243c9403f898a00fc352806701d20f843e28c6f0af615f434f851b064e137405c8dcb0232241408f8d70823335240c08dc8817319a407483e1142258d425683b708ea0fe44a88d911b9635c469b8daf023202e23e2c88b2ad1019e334803f0d3e15f463e86231456524c35286ad03ca493c0338c7f0c8b0d441b74293a2f6096c12f8eb2807f1314149803f026a58840f286eb0e1214c424483f127f231fc02b96ad0c891d360cc819b1cf91d2e7ea8b3d222d1916324806329064e9a2d0cf5d1c6e0534812459191823d1224ac317092a062c0c78e7c892b3a2c0ca8f8a862f3b747ea818920490a4e2628669007e0a4c18b859107ca5674b1096bd0f0208d41238071025619142d0823b0c061a743508495296116462628531062e00fc1499621026e0dbc18a866907ca01c430186f102565af4322848907e2136c61d85af08521644b8043c58146100218bc03f052658840958174852700fc3848985007e1bac3848293062e0e2ea388400862f01f402b429384ae1bac01f8709144221ec041805681270ed48ef4057a902050c18b94cc807f015c334803f1875015e049829317ea015c4c94293812600fcaa7959d18fe029a055c14d0fa9024e01f88c518e2567463f81811691015e06f807d191500fe27d803f23d602ac01f8057118a13ec04983570525024e049819103c21f5208fc3610e2502ae638803f00ae231405581971d7102ae0cb809399a23bc202bc4fb10b900fe37584f9098a12b44b584c9023e14c44458669169228441fc841500ae02ac82d80931e5e41d4821907320ca417474f820b087a00fc07687cc80af2d24334893a807f00fc3a680570f8a1f4c1c5411f898a14c433484f9098a263c508896b09921bac44584ad07f21054528811f078a02e4861818512763ae21e2d15d030a24ec77f40b9878a02e208fc9a7023d02e610580b9007e266c3a5874d0f961f141c58a4a94a345040c2893b1dd5292e71d81591ec50e2e1b9838b0751263e4b584fb03c2264a4b5c669131e25ac5a4498f8cd22e544b5c93b04ad222e4c7943e898b19a4262888b01d231f403d838114a2371c92b87812342109c5ce488b898a01ec1c0866907c225ac4458bf5149611fa60bc07b070252745258474911719a46e38d712e662a342a48dc8898b222c2628c1707ca572a60bc88b182e306cace972f0f01306e262888b2c4204c42cd42b3a64a095e12b82b2982f1314445962102622e725fac0c718fd2db6aa78b9c967b065c0cc8edc84af095cbf848eba10a0a8c7bb44c5911656745b68c7f11d61314b9787810a2523ae59e88eb16d92e56462818118e12db659e888b2b3a31fc5d0892102c22d2259ec88b0cd230ea4d0c4892311222e44589a10e122612445c88b13421c3c1b784fb084e06d40608ad3a22a3fc40ca8efa934325ac490888b0dd6109c1b78b4909121c3417f89a70d62268418b8ad293272d243ea817b1189222e1ab86eb091201a4445870929862cf44c98b9c967b1004a388b9c91170d5c4b5888a95a7) (q (ReplayFast.packedGroup 6 0x3582425cf57209a051480c4727865a18d439341619c62058487c48239ada34cc0ac8d08900f208c40345bd909616f487c48239046385c0ad8dee90f7097c130908a90eb187c312867a90cf1fa4289485d87c22242422c9c5216d02ae28480ab174120de30f862507e25a72415cc5309d231a23ebc1ff0412423a271cc5d09c6314a3e5c7cb0fad1fc6039806b08f91f5e61084e918691f4e3e984e909be2cb23e9cb1b09c62c923e6c7d70f9a3f340c48ed48f9b062c0c78e768f931f4c3e487cc8fa71f2483645f18fa640ba2f7c5f10bde01da3e8c7d120691f5e742901d032a3e0a3e9d0f5029e3dc23e8cf77029e43ea01ec03d00723aba3b8c91d0202271a385c70b02f21dc2385d02103063a22382c70b0e0a1ac23e6d0730a9641a23e5c4e309be30aa3e2d0051d3e063c82947afa22e05fc7f944bb921e3982008c01108ae1e52008c01112de456400887af028204fcb2f802703a212ea3d7d5510f8a22cc0b488828f3308b48fd45c79c2e24246ed446d9db23f440be90508023115c3ca801108ae11b42e390f688db115c008877f0b8e11b4aa5950f0ea327f416345c78a2a0fc48a2439f81063472008c7992cbe115c3d7839f0b8e1d443ca80108ea3165c0ed91c10be65abc12687512bb90046b2f87cb07e2192400895dc8f97451483790f702be39221cfc4570f2a115c09c877f2aa20e7c87b90f309363d4a3d7c7af21f645640b190728f8b43dc825955102ba3d4a3d7c1a117f200242a08c888f3b0d143eb479986a25d223cac755197214fc639427584ea2a8c827477f865a0cbc57a45ff8c8e17fa0b0c16120991cc635a964c8dfb1f445fd834b16ad171e0b680e501b2460447e439f97ba171c64e439d873e0e7403a95808df7454c7f884b5227d19e6458815f02c63932262c6bf0989195e0b6824c8b7b212c838815b1ee90dde1bb872a8ab3510c2ac456187e211d22aec0cb0f0115669e380a08aab25843c945538f420b64575454997e2324c5cc97ab1995151e09189028a431afc35e86c1163d14769ea86a92301131636984e926e912a633c8370890f1ad4a0a44778da6534c37d42d185a2324c27184df196111be23b8b3688af115c243446988de11a403b422b8456009a243d07122a615348ac44778aaa41b42a8906888af115c23b42a983a20aa223bd0730aa6455222dc5f70b79115e2a3854920d90dde1bb8cae88975b54bd58cae8873187c3128680881f2a34b99414da0423d6c0a68e3487d7030c9108680874f40d4727814d1eed0c461888f2d1c2e0534801438d9cca09747a0431186223c7c0a38dee862305640a28e0885ef05cc3d7429b9fde5b64818427584ea05fc0be8ed684eb3f3c0c18e7884c739f412e8fae82e70f941f0868281db0d044494037866603b401b82630c46187427d84f925e605cc34091eb0c89098e3878ce681db00fc07683070392372401b40ed806e188c927803709f24714314861d03c6098c60b8425066e00dc5c580ec84c713e401b8b8b0a620cdc300827503ca15f401f831903c61a7c375871304c631f463f42758602167404c89a884c72e2c355862b0c3a1a7c375871306de170c3bf833904a2125c26d83a128ad080e993883c82e70d8c1aa89750086010440f403789f213ec01b86011259024e29293c280af17744774037806e015c298971c80af00dc91886eb09f25f8c9bc96ad2922024a01bc333066e015c01b86eb071a01a427c8327040605cc1318c23163a2f7442b8c9505de15dc42c8aad10563152131c4f90dd6080c29882630a62170c38785251eea436c14d82f714b609d455742f78686175c449863d16010a6e5788bdf04eb0a8cbad417380ae1bac1c6853100d205cc131c4fb09f2112a101c6c9256a4dec4c896b082e70e3402b8531006e1bac03484fb007e0c9c2e185ed2dea05cc8a2820304c62a4c47f8abc84c71afc1a1840f04c630e45d68c6c84c718e447f86571609080e5df88ff17e505ce35f870f0c864b4437a832709ba519c29090c1225a3dd486d886110c605cc08d820924e21d1410182bd05ee1ec43ca8275195a02f42b042038b86219c21f894504c6211405486fc80af0e3401b8057066e190496884fb0dd613e419384dd05361a0c223846f040614941d383110e26167443a88e51126229a188c6b306210e9e26e8af10d820c42101cb1d17ba325c1018c5486231494390885910c6466c3a285590a6e2f2c58688d715390a6e32092d10bda0e9c4e5899f13a6276432d85370c721af41f54057866e0e3432092d1006e1bac27d84f9064e015c34197d708de192c188870d06021674ad1801705365332188c52b0dd61c4c3648c7f06de0ce4188843908ae2a7c55f820314b9115e29586bf08ae2cc431c823088af0a1c32b813d0c7221ac6368ccd0a860ab221cc43f179e2fcc2a189370f6e0ab2188d46710b245a49148731087e10e4a994057871a00dc375806909f61c241d380430082004c02d886718fe015c8b388e901de24ba101c2870db6461a01bc333066e328c375838d00d213ec27c83270c864b441018531089617b44dc803717ce2c9c616863d05de216462f882b156900de26e8311006d112e3218683181247ac23b89d100da212412896ad072e4ad40ee8387803a5352188c5c30bda0e1c2258311161623fc5a0431181de0c42225ca9b11fe) (ReplayFast.packedGroup 6 0x4be018803501a600dc42e8623006a18741b18681006a00c406986a50af615f434f93a106c231143894035806210a401a812f2342269a097c0350d5a04bc1f0823f180d0f8601a80d0825f00c4a1f8428806b00c42148131006a0f8406980370a0500d621486a50d3e00d438982ff025d10a601880d30d4a1aac2be857f085200dc27c867911060a2c66f442981a6188c984827d84fa078a01ac0350d4a1aac356869f16621b2a01ac0310c464c240f180d3006a19e441180370ea900d601886232612078c1f2870f01a61a9435586ad0d3e09f401b8a4709f6220c163803500fa4a5459b427d8eaa3722097d43f0063331401882ff1a8d00c6352869f0e2a00c4097806f00b6033c51d92fc825f034c352869f2ef21c52018c6290d561444352869f0e221c5409789bb0442034c2988809006104be09780d300f60e04314861d085214c2097cc9b01a61a94355857d0afe2d1c14584d5025e570c97e412f8d561a9414584d520c601ec1c08d6310fa51c46308c4b1a2e060468840d38d4a1aac356869f01a623dc13e80d30d4a15ec2be869f0e221c544dd8221025e4d0458289f884fb16e42b940d38c521aac288827d08be159441186a50c461cd40f184f50ac618745058679193e034c33d8a1b02b203a2069c4fd09fe1c3c06989751485034e2b185650c4618ac30e94a718fa4c94069445f88be16e613e8b2688bf15cc352857b0afa1a7c3888715137608849a08473006357e422f803110fa1a7c35287150b3a16e44e348f7a3421b2a13ec6290d561444355931111ee13d464d86a50c461cd40f185630f022dc4036827d144a286c6e448f7993601f403d83810d4a18a434f8b3d16b6031cbac89e111ee1c425adc56f167b326c59e8b418a5e5d6259ecc9b2c2615ca59bc6230c5618743408c7d10d1220e44195631a96053c68f49a79a06269c67d81531a952cc6352869f23425a9438a4b278d3e1a9438a836106ca27a2590c35b063d2c7e06f816c961706840048cf0960b005458248e78c461874473867c82b335c469b815904863432582c05d01e924be311861d0cfa0dbc473cced0d0116ce2d985fa905750d424a47d78d6a24ba271c4e310551f16116838483071f5c47341798f8a060c0bc8e8a95cb275412689db23fa0772568c073076919e66c48cfb1ac2059468f41618cf2058254fd0a1187e3f5254dc35d0929212e4258a9f15363cba03ac07300ea0c124e8d0531eba0514812463b95a218ec2f9441d883a2742566c68329521a02562d59d18fd18ee1a1832f0c752afe06c816c957b00fc0164847819a118241dc35d06aa211a0a4c14910752abebd58b229547031cbbc4a93a74a0ea40504a738e560ddc369849328b128465499148926b1bac5084887910e24d2017c02b005e3d8a3fad1a32aa250fc07d807313b10b7616e909682930524a819004829305243fa473d8e7a2abc0b581691be1055e5518a7302ae05a47904aaf9c62059c7ab4aa3a0323d5c0a890f89367584c03243a9875226cc7df82d721312a86b998c8118ed2a7e5d9814f200901960328b5b1c3205947974a9b82923c82549c66b22ad29ce7ba9033029e43e2528ce031e3205647fe4a4b9eba38dc0b290e494570a4c85b908f04c23ae2510c6212585287e1e183c9223d284628684d4846f032411b43a993660b541698fa6846f08dcb4e438986e60efc1c483a880ff032c03f49d98912134c26a86f110a9271610489d8906f134c26a86f10769092e3148836847708ec125862e898f1a7435084d48987131c26142ab938a0aaa4e9c9d302c6057478349d3af2a3f124e2c433086e3b9a1e5c9d3138a451c1e5912093b307f479d49d3879a274a218c43117b1274e1e383cf225127161e483d1224926e6015802f1ec126a627d84f900ed17ae2f485ea92471b04bb648cb9246232a4d3cd031ac1237e46f8f31053e3d1a278c1bd09e1264e2d7866693232a1c55897ab14e5263e67781a0930b0f24344c0af0d1125de2e19519168925ae87984b51f8d08de11b94b092cf114c5b1495192a2304c22c8c6692a3114c9f44947964210fcbd58ae492775b545b245a98b522ee2271c4df09c524be2e5977f240e2a82474c22d066623a4a1e975923f5169e29285a692132c9cbd58aea8be70cbc1968a58872b1b242f98394896312c425b8fc2920f575c88949059e9638a40b390d892071e042ae8a390ae523e642483151bcd213636e884c91eb1b94695469b90c61b049a886090d3523a6199974886fb0df4ad6442b88d61904215436784f20d9a426c6d30dbe2e5a41dd04d1c62051c80c4785aa9e025239ece4d21f205947ba467f8e7a3082336c6b50df116ee19b892d01a116a660e96d516c5169e55587b72851115636997108863321c33f8c5e877301dc4ba859e8453472c1dc41e98af218d435a85cb0daa16ec426886110be49c440d880b0b52169c33696c70df207f41d184550862048c3a9883b099a1e1411382292f5607a2259d0ed21d612cc7e048918bba22449b748e583b63c9a2ebc32d0c6a480c2eb88d790d61d0498d48c18d7e4daa35ec6bf0d7a2f7a459c32f065a2bba257d6832d410b3eb6382cf095d22c6b41866c914f1aa438a48998dca57f2406d0f51f9212cc87d46c38d86203212cc2592d3d224e2e188a291234d74477488b8dca0a2494e4883aac6)))) (q (q (ReplayFast.packedGroup 6 0x18aa13fc27f0d790a9629086350e4a21648cd887f0c7e4e5c152487f90fe5c32443ca1b1431191603984ff09fa158c4ba86850e1e0dc4199807309fe13f44ba85630d0a1c3c9798644854b0a945e446478d921774323936091070ac4595483195f22fb447a8bfe84b30a1412c883090131b646e247b58dd626bc34f43c5878a1caa259c9b3109512c625984b112d501ce297857300621ed4659880911f61a9c0394809a4425ea408584008f6b15cc01892210a5e1ed4a7d880890fb0c54478407380e605d243bd6ad003d217613d92fe85bf4d2c12b40318ae600c416f846b091211c442e807313b121762b9803105be11c4b0980e92d5a0d4413d836f06da4d2c13f84d3098e2ccc1da4809a46a095a0bcc54102f10b7e2b9803108d6202416f48478662289a404d2350cf11fd6aa5840080e7553c40440318a5e01cc2b9848900621fd43da8808806300c43dad7a90f6900c60b8848913fa1464599861f0c5a1894b1980310f0a134a411c0df03c24d249954809812a1464065961a8f6b10640f0825680e714bc03985728cf3106412b42df85be05d2039c67908f201cc0858799856605d2145ca1706e1051e6498cc917322fc4bdf81e280ff0a2c188954b028d00c6018807e898700c42614237806208da11dc03104751c160188704855300c4154475580625d4a393c03127f108e601882388e2300c444b4599806216620f8c03103e1104e0188412894700c425145f5806217d2034c03100d11c2e01894cc8d9700c4bed46bd80625f720e1c03103851ac601896c48d5b00c4b0546ab80623e62352c0312cb91a7e01888c28d2700c4a404691806252e2346c031297d1a1e01894c0810f00c4043462f806218ba33dc0310d6119e603580c50216095a315cb81183e2f6431e832d2fa918a604f82270349188e53d8aa714d25eac54e461d8c6a08c20fec1fd191917660f38a1287eb0cf4bbb401f803e00941fa85fc8b730cb434986870d1a5d422c0c331118d15fe1a5952480df1a64037457d9d7a3aa416b8e6e8af70cc445a454f8a9e21648b482ad0d2231622a7c725126e1a3435e918718ad13e65b796d5178912ee8cd97bb01410b3e35a977f10be202c32685cb059e2382160c64f0582342a16fd54b05bd124e25d96a6878b2e242258be281f3553c07d80f92aa201ac00d83c488bf117c74c8185030239da22fcfeb20d510a639489f6881f124cbbf431185160c421f0c8770487212c121809486f731442268c86828f3e1c6fd81471f390d7e2db91e116fd0b862a1854116ed05e62a18c68817305e4170835f01723fe21afc17b030a3a02170c70b20a10b7e145809485a31a8c45342a5980623fc5f3428bab561004085949f021908a61bd822885031514168427f81ca33da03dc28500f509f62d6827e84ab5e64455425185ce221a0f1c52b0e4d056614497b8806f13e401b412f8a6a4eca074c3330f31014e296805280f70d24170406f8dc20b7a01bc4c70f6900c631486ab0a2201ec01b806f108e09540748159006e01bc018827d025e09440f1427d8c461874214425580f60d8c03d835f01d20564037803103c74d1c22f81a081d3056403d806f006233ac1ec86a50d561344311873504f901ee01b807b025a03a20acc03700de00c435286ab0a0255a41eb954f09b503a6145803680f703a401b806f0062188c30e867d00f635c45d88dc91b9637042a68a8c81d315ec0ac803101d10566018857d0af617ec49781590662188c352873506a10566018857d0af617ec01b86230d4a18743408c0b00e21aac356869f01e61b2a01bc03702b2078c1b2828106c6095201bc15903c608fc0978363054a188c30e867b006d0a960ac81e300de00c491f8cea83c701bc15280310d4a188c30e87350cfa078c6e48dcb0a762a32152c15900de00c41f093a118150566207867902b20a9222fcdc91ae215346e044298cf601ea207c06f054a04bc13d807a854b01bc152812f14890a96311861d0d0201ee018840f1b9236dc2a78d70806f372c018807b07021ab42bd857d147e0b2c01b8d7281d315f42fd88e706e101be074827b00dd0946aa3825480df01bc128806f054a159c33c812f00dd0a96074806f0ace0562074c03100de03a4128861d0c4619f423885d900e20a2e31486ab28ee1462128c52f0c521aac28c97a928ed03a603780310c4618ac30e80e908e219f42ec821b04a204be35286ab0d5a1a7cb0986ca81d3158c152406f825e03a4037812f0aca2912037c12f00de03a68d08c9a80df04bc30e80e90c4600c4356806f047e366c165867b154204bc074806f047e1ab416580311a4101be09780e90aca188c30e94a706e200c42be857b0bf61604aa688830a5e0a2c01886a50c461aac2bf8781120601bc1db40e9825e2854121812f0c461874a5380e90062091c19b8aa081d30b9c09783e101d2188c30e94a7064e1a9439a84dd0a3600c419b833314e50a96018807b0702336c152973287c300c4311857b0c3a15f434085fa854b00c42bd857d12c60a92097c573025e58dc64d412f87c215cc09786ad13d255cc1b282c687c315cc5a08c9a825f0d841b1812e854b00c42bd857d15ed04be01886230af618742be86810bf6344a069c569190500de6d08d37054a35f201ac4f5006d00c60188035026a034ca0280d3006200d40978bf513d1) (ReplayFast.packedGroup 6 0xbb61d185cd28ad0bae1999654857b010c97a419fa6925b6a008c19f17ba0bac3a186a90d462e1419995452326004464e8aad068e0af493b858b192e315499a976a857b2ab40cf8bdd170a0d1c175919306660bb464c8011193a0af462a933519124efcbbd42ed833e2f741168011193a0ccc17642eb802232740cf834f17b90046556834d033e2f742738c9905d621ac3a088d1163a004428d938509c900460cf8bdd09ce3264556834d05d621ac3a088d1163a2e14198830b033e2f744e5896f02720fc4556865d0e525cbc2888c89090221cc00181a709ba0042273c30b155a19740cf8bdd13961a9419980e9116e198462a8b8528e2025ca3d8c970a86027c8d3805103ce21bc6448ea724e20cbc3c88b1d0562191458544e585623252185caad18aa027c2a18531228a3bdc99a94330295067e1858c9d033e32645c2833f07db1b7c2eb430b86162e140d0819f193219f458e8337155a166464b86650dda28cc33f8c89005a09540808fed1f4a139c2728b850202067c64c8aad0ca6089c144867d18aa027c44f8e7d07da02a4052467f955a16641478c968b330c2c0d08b85067a0a240cf8c990b965df4a638599020232222ccc67d163a04e40ec430b8dce2e1419e82890cfa2c740b882ff155a1c4c11385c3065a0c2c3dd92710f224de464b42e7805a4f6a141c1710b31067e1418c9d0cc6493c6448b8502021b9419e82890cfa2c7409d97bb033e1ee40d387a705c60b9c42e42838e520c1c47e867d163a05c41418c970bc61ba49bb42838caa0a0c644834509da21ac8c1830f15590a0e196867f0db619f458e81710dd61c5401a8069058e0a0c8c38c548cff19f417f8b1c8cfb215c55694d1067a2e120cfc289033e150464e9379155a325c419928d1215067e19e8101033e1dcc8c1883315591036375870a85d7478462a42bd834200245c281a100120d3c4e586ef081a263c0d086b5057a4c4c46842bd834200244c782eb24ee5b1c64b41ed83da2ef415e867f18690af615e8c370cfa4f6c01692f3186519f633e8c330c6a07b45de8b032e4a2a4233ecb030cfa30d438182bd186e07b45de832b0dda2d9c61882eb0d1e2a42381c2bd11f630da33ec2bd25e630da0f6c2bd186e07b4a978c3283db07b415e8c37069e49dc618867d186a2d9c38182eb271a2c0a381d253152119f615e9509186d07b615e8c370d6a1b0461a81ed1605110635a86d32e190af65b38441177a0cb415e86bf184111063818c3316ce09ec32188b7038e304c54893dd10de207493884410b861e44b318c312e9630ba220cc1327ba21bc3f0809f0cb6150c341867d088e19842208c310c2e5112381cb67069634b4610456d80e615b235ec7450c2b14e493045aba8de16ac30a464583a21ed231fc6d3283a5144178462b8cc24ae48c7867c8c1f27e44ba86808bff20a4a638747031209a2172c2270dc2079c172417782ee3bd220fd47b083d155614990b68a9f1fd43e0422f91ae15fa115c22f0455149e27984f712e90ad635a9514855f01cc2b1831109ee13cc4ba84390d0a000429784890a324684157828b28ea05c4198829112222ccca3293912b290abe1a8887706de0db4b589475056a0abc0b88b3329550fe69938370862301cc0008a3927521e62160c6832b7a0dc203fd19b061d000603984f5275214bc03f802d00021554a1f83110582324c5c68257020256ac1fc42c189ba146c160878f0a4e1b0458d45278c9e1e3c34580028583146c2938add14d61504197834d05810c4603980010aaa13f427f852f00fe18d427a802d09ba146c188854f0bfe2cbc19780ef050a28041738333125a0dc22ffc51b09ba00b42aa854f27521554a1f810107f215eea3882568a9f2dcc5cc8aeb0906153a2aac2ff108e46842c0454f8d7e5d0c17743118d7e14bc27a84dd0a36193cbbf885f10b21fbc8b483110f1e149e9d48a6d04ae05d41a695ab23424c9c8ff806506a60a2a188c4830dba129439683390af603bc3d0407f8c8a01cc0009509060e13fc27e84f50a5e072405093a908520c44647810100fe3f447ce91a1062a3c440ad8fc688530d2c1a38ad4862302849d4851b0622332462784830dca040431e807f1fa235148d08315063657f48c08b4a8623028436f831118662ae431e940f10d61d049a885bb16550c4605084dd09060c4454b865d00050c4605083110dd2120c36f863d0852183c325865d26e22b24afe84a78562297a214c48300060282188c483094e000a0a3d11720a606047ea400180024de40a382a5885209fe3cd8554828f01cc00086e9028e01a44e891ff19e605b43868692828f4de41a8400180e613f427f892d0a5e191403984ff09fa13d42b193a910ee5ac4bf985bb00020c9c9d283710e1e044e5ca8b4880031bd400084f50ac615140a393090c36051c01680a1275e1b9ca1f93a90a360a94bdd813b0f7e21942a786c911de17fc9c785270e1e0dc4089827f048e0c4443c8a51137e27148cf454f8a4218ac39242a5950e10fc5ea83df17d9051e0a383390ab20dbc3878b49030e23120a3d43f0a36051c36488ef271e1c3c381837104fe091c04a4147828e153c46285c30549153e290814701420c4409c862b0e4a153c42c97bd181918ae31e86391881153e9e885210e4a1e0c2a7885f17da120c41841478a42221c43f81470a7e)) (q (ReplayFast.packedGroup 6 0x18d40d0874915f6535c03f8858834b06945a681a10e92459c57d41a583421d2457d8663249e2ba4596853514c204ec3a48afb044e069404f8b16848f2c94295840e82fb4164771817d1fb108f681083572005078e1ea949c83770304230414b8296153a0bfd393286a1bbc348415f8616132c9d441458c6a1ad419681bb0e3d04a62958010822b1efc43281e30021024637580910c0e4be427d8468813b0cc41488c068097049caa78105052a0b1a014c04b1d9a00a474f815b160a3992014c0291d86011475980431cfa0d941ad845b1dba0a4c623404b80523b0c1b08e9f009600a476180431cfa0054ac98e6502fe051476e88191d15012e02580291d86010c04e8353103d02760258e9f1bba057c766404b9bba00a476180150096399499d82bb056e0d94126404b80523b0c1b081651d9900a60148b051cca010c73e84b7008a099c34b81151d6607fc179402980ba005414e81291d4a00a41238ecd0542012a014c29d002e04a475284b7008a010c1338eb303fe39f408a80471dd600146ee8029054e399434b82a10eca3b3411e845b016a119c04e83bf1dfe58547724129853a04a2153c29d054d12de0218e7d008e3bac25b8efc8253017400a81288a2f0f34091875288df51c40a4445b88de410c22d85171f651396375871522d6213a22dc12708b606d42728357216e57a480780c1031e3ae2272d0b32bd2403c06b814f1e89035e06b94ae88b7148c7d984e508b5139e1f1885a89cb13948608151201e139c29195e91f65139627290bf0aca139a272c5231f66010c26e807321861394a388eb90b160644807458baeb2592c63244e58a463ecc02184dd00e61394af4859089cb1394291c4e70a2f430c0cb818d1d7219dc80744e788de410a272d54f1f6511be2378fb30302430a237d0c3030a05ec75c900f01be4d2404181a70516050a22dd54f1e8910d629781b4880f08844ad43ef886a39ea160c6530b9622c4bb042bd836606c403b421d8dfe0c54b4940c989ea1bac15e92b70d42312438c80c90d0611c4239859c8193032427a82bd0e32087437592b70d423124181807313f2101a064c4f501910af627a85e30bee0af416d96e710aa0fbc06f82c087df13d42fb85f90bc624ac2b789f10e350b069c98072857b13d433840c9857a16b2019c52f0c8211ac064899907de15d406380330362116a064c3ef006617b4235864109ea13fc1f889990a5e128422d95350a2e1a1c064891905810fbe01985ed0a5e0fba215caa9068e2e02212c7ab1eca127489c4033806616b4a17846b10ea14bc2158641084a018400c823f2c2e0e6a019d42f08d621d4297842b0c8210942ba846f00325a5c11f803288df50bc235852f0aea13fc27e8974880f1c641b2857484cf3acc16b8e7c827b1894984411986ba0d540618267065a5c2c87d40fd81fa099c08c835906aa0d7409e851b065a5efc685413d865a5c7409e83c102720fe4203413dae3a0434085801b00d6028c23740fd86aa0d74291954f01fa5c7427340fd89ca148c1a782670232162c2dd851b2a9e03f4133811905120ce4360813d0f4a2024395866329f608dc91a883a8b7709ec557872a8b1709ec9d2452386ba030c12b44e584ce0d641aa834f06ba030c1968d1d2a9e0954163924f19660a54242866503c25ab4568446fa09a59ac203d019246a3472185c69123d1046613383a306b20d541ae833926f2046437392f30142030c147830b005a32cc411825682334de413383a306aa0d3c1ae8119018611bc3778cb3080e12241ae84af09e6524443b8cde88df1394257802d08dd13960618b8f16f2338c41a41198186099c1ae811909ca32cca48825689cb15142804119a6f209ac22b87c9023211be13d80a08233111c28d8825065a0462203cce3065a3b32185c26b27b61c5438c86b30b861d6c1858a6f16f21e2c570430b88de4c0428d832b2412194c52b426787460d3c1ae8267061609ec5ae8b5714ca030c5a88539013e114cbc58ef1196610043f8810a861709ec5ae830b051e2d7a185cb5d26f212bc21f84dd005a5edc5a9428f895e09e627a802c84cf148c13d830b07460d641a7835d067209e413b8267132a12ba133c27704f2101c4d487190b861d6c13587c915022f3c04f8267051e10fa203c6e704d6101c01687150e321acc2e184e50b8609ac53e80110ca6482428d875b08dd139601684e514fe2fa4329858a89cb120c2cc8a8115ea09642724599825e1fdc3a08a30880f2a1c5fb8bed15f24ebc20386e50e261b242cc440782021b942e194c7087e101c2cccbe317fe04bc24186c50fed148e13d830b0dce0e8c1ac8355069e0d740b893db0e260f942e1821f04f216ec4d48995026200b41618bf717da2f8c0e381db025e2ffc29187fa8b17147c904430b84f60c2a20fd54f08010c2e1ac8355069e0d741359379236210fc185841e895f01cc2b7430b8dc612bc0f38a89150e1ad42e586350c9a4824337851b107215bc405830a895f40f4855817b030a40241fc8eb2883f09ac20f84af0a724cba20fcbf70342107c54044af94f62f5c5ea841f8c6a12ba108c211083d12be2579760848b00240d04237848a08da273d235167513969bc843e8013002400843a3869e0d740218041008a299c1d1843f112a176448643a3865a010c1ae835500823472185c4dd0cd9) (q (ReplayFast.packedGroup 6 0x30ac0d48bbb008e24ec6164047808e1736330924e8353011c378817105221c2a023c5cd185a30842e48c2b0cc22d94b6a8bbb0662011c31881a8808f5b545dd834b0a821b5c35a873127e2146c023813902c657922e6c6ed11f5172633085bb8bc610122d6ca210ae6302215bc48923a614642b18438818b189c31080c5010d004e00982b68527004c149409180260242257c013095d0af600982bc8adb004c2b6428f80260a3a157c013055d08ae009822a8a4f004c293459d802621da018c0130061162e009860e8623004c1884073802601ca000c0130001007e009801e8b0b004c3a84573802616122afc0130bd5155e00989a88773004c1dc4523802617ba234c01308d1140e0098a4089f7004c44d427d802609f226cc0130b5912d600985c88113004c04444b3802620fa250c013146912060098944857f004c15f41a9802606a223ec0130d0911e60098a2e88cf004c51444638026289a22fc01314450fbe0098a028747004c4fc4381802627aa185c01313c50b3e00989dc8557004cac6416b8026273a084c013136901de009916080c3004c4d7405f802624b202ec0131329016e0098974808f004c4b74045802625a2021c0130bf9009e00980268083004c03b40298026167200cc5572175005e229855e802b12cc2de4013808e010c02284d30052017402d8061002606d423e8015002e1f244fa40178a7e14d44d2401580b60184014801308fa01740da80470086011426985cd035627d400b89a4802700540098380802f01140238041008644e41f784b502023ba404f888e802b004c030802900b6042423c8047008601142698041130e268c502844d1dde027c456401380c200a402d810908f2011c021804509a6017c0b58a67002607b44d18a0508c61134296895d14124f94373857306b64bba009c04700860114269816b0a7e0aac084897b0a5a299c4d88019002e004c00a802912ae245c167950913790aae084853f12f6006400b8013002a00a44ab86371296119c4cf9777046229a2084c01500264c44a98852f0d4e04e40a182ab021213649a6830a870301142c5430b834e011c021804509a6271c4f795e51239042658280470086011426980410e02117c249815d09360422155c0470086011426984d902d504264e39061096a3e72022c04500ba018428586010a05011618583a3160a0fc402e8047008a01040218061262214bcb2586a70a0e05ac08485bf0bba1284af985690e02124c0ae8f9d20b2127c3b8410987460c2c297964b00c213ec00a80132a62050c988848107e2006429195f307020e6c15582b1133e042446e42ab8746592c29780470082010c15583ef0a561dc2291c041008615a412b42ab8052011c02080430e0202dc15544fb8052011c5278a0513be286c4db8a37074a14ac89e430b8052299c565802d146e00a4016830a874716ec02e805b036a15a42b283a30026026c00c8061072e0ff21d1c0430082095c02e805b008e01040da8569111225ea185ca05117e13ec4db416b993e270c29f8a0e805300a4185816b006614ac296898280530c2c02080290b76010c1d185670d6d0e8e18583a302d603242dd80470082175c2b2888922b2270c2a089a282d717542dd835d061605ac2b486830b861374023804106720e8c44489c3137a2284369866d28a211520b5c5d50b76016c1ab830b008e004c020804309a6175c2358567013655fc196816b01d225520b5c0470086148c0b581f48baf0e8c023804309a6010444489c31346327c2c545d58bae17542dd80470082327c4e488a1115a162cad388888baf17541d180410086232450789c3013e14fc73d8101127d175618585bb008e0104021806109a657342b48889133e14ac56945cd808e010c8308f9d20d6175495345bb8082010c12b45918de61a7a1d1d52f0746010400a80130086050c20043a38b22475447d86a725e6198c53380150026017c030952f0746050c56685670a25164602e805b036a01040218401002a004ca9781428b17011c021854fa2aa27b48a04523808e010c37d44fb813e011c020873e89db1afc3c744b7886639d2233c33d122d118e5338acb13fd0c2e02e805b0082010c0da825685e71e140ba42bb89121bac23142b781ca33d40a142ab8556253a153ce95030a0604738429382e227ac33d42698a2a144c3128694848f198c35541fd8cba13b20f5c09f0cbe4f040fe826880ff1d2457d807f26f229845748b45044e0d0432c828903ce2c5c04f83df04d22cb43c496d7196501fe3a48afb169a0d1403f8b170a86091cb258b0905261cac0f5886b0e82565c5924293962e01fc123964b16120fa431e8b4d0cb6150c3a48afb068a47d41498a61044e0a9c5a2857922de0ab2153c2270cb60d1437885d30c561d1c30c429380fe091cb258b090c7a2c5c5a691f512020a4c5a294190cc2179c30782bd09ee0abc2b7429387d2150c3a48afb068a15e414982ac848f2c5c3a48afb169a0d1403f8b2d289a21bc3c69271054e2c24123846b14c2089c9e0826b2e761a0c3308976848f2d343a48afb068a2d3458b872b165a51344358741048d0a9e3a48afb068a1b742a183e9054e1cac22687e3013e2982153c63d054e15dc2bc8b3f168a19842ed8404854f0fa43a48afb068a5134149c86f2eca29820d2c7d322a501fe53081a50e56) (ReplayFast.packedGroup 6 0x35c7e481ff03e24062102c56723d507feb1b817b81ae02ce7e4904d030243ea056c0b3015a38c206bc0d7209a43ecb85817b20324d2c1fc40d781ae43ec1028ecd032207fa102cf5728e2331c0ffd5e92031008e8648205004641f20f8c18d21f502b605694711d99008e86481ff0412083484d90b321fa07c4011948286eb0f0c1e490ef06ea43a223bc2fb2f860b1220bc6e90de2141a0e0c3752c12105cae385b5038258cc317446d843e01da222c56518fd11060b3843b9eb63c240cb8e5c880b438c7df81971d890fb61f68405030206146fa94711cdd101623694711c690fb68288f931c22065ca388e928733433c0cb8ebc86fb0df41224389a6920dc21beccb325e6122437793792a12167441184db006e0ed2037c3df020214fc1d2806e868711d469f829e85e305c40bf429f8ace01ca052d3590ae23db42ae87c081233ddc0b28e4e8007000c0528a81012214d453f4003853e02945408525000602448b98a7e853f0294540852500061ad407e809114fe2044407880b0e821f949c285c30b2e2a0a07ec0a51502024453f85350006296436b8a650202141453e40a5812229fc0528a8b000629f42a0852b2e2a45642b28310814b0a7c543809114fe000c37a866323aa029407e8a7d14f213848f18cd51506170cad7429f94fa18d400186b5012229fc270852b16a61c7421f885922d24de4bfa8a8a814b198c8ea80fd2e7502460018091150e29f40528a810a3e13a435a8a7b04fb14e4bf640a594fa02940488a870006592c53c959710b245a414f85b6814b2a2c53d86ef0006024454386b526f210fc05297b72efd02960018091150e172c32886b510c2217c938880b0912279a048c0911502000ca7d8a8b0da61ad4b258a790ab621648b4952314f5024604894fb1515024600186d3012221b4435880b0e8229f40018a9905e2519c54185c30b2e17ca048c0031a3229ea001ca89012229f413e8a87019229fc24182ed151620b4532800306a21374052427d85da2a2c98d885922d215fc53240a58192136413e80a481232a241768a8b15020244543834311ae18ca048ca891502299453e82ed151614ec8b2886b0e8221b493a8a992b2e04bc5418a79012229fa1a1c79305db4bcc54382ed14fe29ec53e83430a662a021a1c2ed14fe29ec29f92f3150e1b9c39a93790c4a10fc1d28343091e45021a1ca7f14f610fc1d2853f2622144453c8001089a16742b383bb22690bb653d92f3150e0bb4540827905b65b9c659937926961c642ce849885db29f49798a8708a628c435e8862853f1ae453283390f2649dc21f932110be0e62132c14106150766194933882ef05a468e4159890615e43708840815326b403f409d89ea15b2027ca8f009e30b404e81ed1822011c31a951306720d3c5dd8b65044e4de461388a503ce1b8c580843b03b204e40ac409d808e2a3c256809d00223044334809f08a611d403d409d809e30b402384ad005a2a3c608809f0a7e027405294331df902961888574813b304429f92a3151d01ee7789433020e4cd449940518a6a4552027ca8f008e013c02880a51856011c31a807b0b86027448a8bba813b05c437482ff0e2e0a4404e869f28f616fc261837c814b011c03d85c30ba230942cb804716020d34197844080f72d9403d8bbb06860fb4023407b80f60144023866906620a445b286df245e21b41588c252c8a1624615809d038e1ba4917886f103a598c3238c2480f7011c027cb0116ca013c9174051984e014403d8b01065e01ec58086c1184e011c31a86db0c9e4da41a48b6480f7309c02385c5184a01ec1588bba80f7011c31a8c270fda2c0403d85c30b8a0a7a03dcc2700a3228c5b24047808e309c0288c2b0daa2a3c1328c2d014a26241a6886d0f4e2d94b6a81e700f62eec8508b012f964df2052c051185609946168339008e309c60882ed151e1154436880b10de49c43f0878d0cb230a40bb897d1302027c156854303da4a4435a86d50a8a0e2422d86830b8611dc37c88510246133405480bd014a3bc21c4c35d0a4e0abc2ba42ad813e19642a083a52a32110c22285c3088e185c9e2868284cb011c6138a8f185253ec5b28c2104ca0d3c5dd828907be3042132d1d5185101466148177055a2eec1328c2d16ca2a3c61480c91842011c613805118210ab6614838916ca011c6138177185203246108541068a0ab41dcc86b23065eea0bbc177008e309c6148b65151e079c321827b05d603a4608947b28e22f421c4d2f3185905de5dd8c2902ee00449799167185905de0088047184e30ac0bb8389185a14ec92d886d0f4e21bc9388047184e2d9454788a300f659442e1829f16010e26a7d8c2882ef004461085010f962d94080889d1fda41b4086810b246a006c035902f014605da14fc5971849011e6148047077230b414f8b01151e172461586d3095a1aec33085a30b9a309420285c318220d3432e8543013e503c437881d0fc259c422387e30886182c1c48586880b172461586d3080917362e48c2b0da6176c202c5d318210ee62e6829f853e30b43768c21160217246158b65257e547c19c8bbb02022024bc787a4853f30845808c110b9230ac35d86610a7a196c906886f10d620743a0827b080a5d2c2e18c252cc611dc14f92e48353003433083b900da162a006c66108e20032023cc290b92))))) (q (q (q (ReplayFast.packedGroup 6 0x28820dbc0cd0a2105ee84f90b504ba3b620b5c27b066203420b4c289044e19640f387910bfe5df208fc34705c9044647c89cc808b011413240cd8ac60a7a02fc369001e0daa02ac3290f3d014e19780528093099c761400f80be0d8c1ae939d019a003c230805f06c60d941ae811106c60154024832f065a2b62088c2c70d521ce202fc05f06c6015400780cd06ba118408882a505d219dc3a54111819a003c230805f06c60154024836506ba231c119874b02220cbc5754111865e1e8207ecf750542436a078c345069a03f2051c885222d012600780cd08c20d8c1b2835d01460124aa280f111b22a7a078d5e90785035e59197ab15f10126051836506ba43441b1802301ae028c024800f06c60d941ae832d02220a8457a82a101e22bf493b91b1276e10fa078c2a1034e1b7cb1c853b10d621c43a0877701e2428416b81a3013e2bba078c26b03be51ec46c91f320fe00840db860d27265324a5e8fd50eba03c206bc0a306c60d941ae811f01ae17cc088c2110096044208fc0a306ca0d7486840a386c603341b2835d023e05a4011816b2bd24e4c00d80e101460c8484b90131d860c24130800282d70d741b28363023e05a416e8fbc82d323648d8954524ee019e033827e823f012408f82a101ad047e16982d506c60d941ae81090b0255143d088d9068e298ca1295e91f5d042619e8347000503ee2af871909925862024c04900bf003c06688f280930d747ae8f1306ca047a007c1b102f603341b2835d001e4f9413b805d05a21d0c15280fb019a017438c816b08da256c107400f84ee003c13d817b06c60d941ae82bd009213cca1a805f0212551491e86af0532117a084c1b102f603ec1b1835d054a008c7ae81692229017e93b939d005a46c45494049801e0d740e681b1001e15ac1f7817b01f60d8c1ae80492a8a0dd2024c2bd001e15ac1ea83db036201240bd835d11b2017c8e6848d0e861a74ae081e880bf0d741b1800f004650d4b2f805f247a464ca9d8012809312cc0b5856a801f0424024800f0aca0d740f794ad07ce07a20f7c1090092003c2b2856702f60d8c1ae86cf03d2544c93b817f01860154459888907765ab424a41e9836205ec07d836306ca0d7415282f5079201fa084c049036205ec07d836306ba0424a89823f05510426a19804902120e1ca1a8a9a821301240d8817b01f60d8c1ae823f02121a7439c82a8821305ec10b8049001e159c0d88363019a57041e9810387a2008a02fc3f903f501261b1846306ba5514022953b061604240f8800f03d215940f78299272613549ae86a3273a033411983070a3606c40bd80fb06ca09ac02f827704f601241d695c10206072446d821f00fe02a4440421f85ea06640cd89731ca5042608481f18d5207ba084c1ef02120d741b1954503d254ec022830b06fe14bc066835d06c654ec04d856503d21344a1a800f0466159c9ce81b102f603ec1b2805f07220e7408181f1043e06640cd842b096e39ca10fc1f106960b820f7c35d0e8507a635781e8801f0d8c1ae800f0d5e0dcc0f4c50d0641003e10f82bd019a06c44ad846d02f60d8c1ae81e90bbe0dccaa291930e8607bc0ee86a90532170400788af00fa009a1b9c21f019a07a41ae92770362256c23685650ace05ec07d836506e507a6066821f0362256c23685650ace05ec07d836306ca0d740f483a9286a57a48e6832106e70a94107d0d11eba444487f9107221a048c24e8373041e445a1d4c363004607a42b280cd043e06c44ad835d04f617ec20a840503f7134c0bd81fb075215042a7441583d246c41ae85fb07f210168c9822d0cce143c45443f986ca0d741528a9e822304447ea41e9a362033410f81b112b611b42b2856702f603ec2a2836306ca0d74a89939d23aa1ce439d80c3286a17ec34e864b12fe4e3c11f899b03d20f4644488b287530cbc56f41e9875212c40508b93172e2ddc0f48b548793434488886f722310dd602a873d2eb20dd21e1c32105324e4a1bac63b05d10bd646f861085d340940a78f5c8553008c31d8e3702ca3d72106c1911db905ee0d8836306ca0d74025817b264e51dc161823f118e0b1c354873903ff0a940f8c405087605940e0ce351baa065c6fa417b82f60d743ef836506c6012c1529433062d05ee1ae87390e761a9cb43411185ae4282081d0dd23b223ac03f40d786c6008a06ac38105260aa403040ada8e234bc056841081670f9442d40ad81824becaef402380460154056904c80ab0834a3880231c6202d485980d71f9243ec1ae81fe8047083405990f5004643ec2a6904d01ae03547e440238166035c40680d71f92008c02a8ecd1a3a06540bd405587f2035c2478fc88047015405990f501ae3f240f88f57022200ac01d8023099a574c24d8c0521f201cc87d957f01ab063406093252031008e86480b321ea035c7e481f11eae044401190e92e1213bc40088030ec21d6434b82e9296d015605990f501ae3f240f88f5701aa044402a83cd07920f441e1837521e243a487e90ef002a15cc86481c102061d9c3b187b30eb2105496f8a5309d60bd220ad5911252105439e41c181ae3f2416b81c12135123e87d835b03fd05ee1ad90e4816705ec05980d703e21594abf94710e79083606b957e8167035c10680b287f307c4a388064841b035c63f80c12afd07fe0cc90e483e3) (ReplayFast.packedGroup 6 0x128c269421385220c949a58125118d04de148821323020a4410982c7026e0b2c10c84a0846b0b4c0ad81651be5084e098821309420a44966847684274b340b541dd88de10020e9c4810d050746b89842f04c906feaa7859a8267597c1d940578266015a0dec69f0b3a0a4a0d2c85f10da4dca0c1c23f0e31055633487f082a3003c22d414f886e10cc768407582aa05446f8406d9d0e065c7c2405780ae01d4bac8c79018e10d40a7806d05561924524856a829f015c03a8c792eb201b41f7407580ea015cbec836106b6053caf493e503fe0d8407ec00f009103de2848ba102ca008a03ac67700af060ca38818300da0aac1b0835b001e015c07b960f00e903de007835b01ee464c0df80fc81ef060c06380f700da0aac1b0800f09e20c142f4954c80af060c06380f7096a0d6c0d282cd037a015c24a41a586c20d6c8c9800f034a008c0dfc63b0aaa17ca0d2c35b27ca053e036830481ef060c0d2806d06c22a8c00780f706c20d6c8c980231a8e053a03ac73700e9053e9d28509029e1f5207bc0c7040a0fbc04d801b01ee055a0d2c18315460d8400781a50d0650bc1d182192df106960c18aa309b212f20c1c06d060a0d841ad800f1a8e03f44ea943d0e6e18ec2d0406d83060d840118213043201b41b0835b0916003cad29471045a06920c1c30104260d841ad800f0306464ca388023034b28ac2f94183860a0d8424540fd86c2008a054c72b03924762024c00b045a00dc0548183018e5694bac80492a8a0fec02f88e3072a00a2024c00b045a00dc0548183018e56941ad871904360c6cb1b91812bf651ecaf4975928e2092c129851118f208d4b09810f034a008c22d802f0092074407e8197079a3fa20d2c1bf225e00420c1c323064a0d6c16840a988c6002c063822d2b4a02a403881cf18f2002cbac80c704960bd498840a9827e02a208ed1d9118a1caa07ec02308b6060c017804901fa437485582510d1101267728ec31dea0124732849d05422b7207ec97f015e065c7898263023a2792054c00b018e08b4ad280a92eb258dc2c0947b28e200dc0ee802503a6094c63c923f048a109c087839b004606fc20e972f01fa0692129c1b107de14bc2b541dd801601f4bac80c7045a5694054824b2c6e1604a3d9471006e077401382f50726597c988961318f2091408781bf88b600bc0e881bf229e42ac77e8249879a1a220e8d12b214e3bd48a483c70d1106fe2a590a5224e261477840a982660d6c10c83fb060900de00580c7045a00dc8cc8868806f118c0059759026a31e406384452cbe034c12480371492010201bc1cf0089002e01b80a9045a32ac4ed824d08c604fc8f481bf0a220a7c17a84ff09fa073c15e85710016095a0dfc463038e00dc054822d2e7a32ac983824d2dea14340df856506e2122c38394870e1a26320dfc22d049a276c655829e806f00dc1169307049a06fc18f835b045a4c1c1268037037e0c944108064806f02a40e8803706e10746126954507f648f4572821b2db500de11680a905a20c9409c825303a215ac28d824d0e32086c2e1833905525cf46559307060e071c0d882bd036657a416697d90cee01dc2af895b006e25fc16e8889161a2dd462d892318bd0b7616e8309100a1094290832f15b62c54bb68b1886130724184830b07d211343618cc119761484652430b961e014c6314309896214fc2a0832f16310b760f684b105ba14fc21242dd865e2bfa129c0a9045a5cf44ea9307049a1c64168821b064a071caf482cd03ba498c012964f247e4f8a0e8c0a904a61c641269307045a07440df8b2083a308b4655973d03a1094e126821b07c608b4b9e8cab03a20af423f41d1895e11d20e3c0a901a25a8c05496372be902a60e382dd118e08b405486a9064a58dc1b841c7845a02a4354832505ba0c2405486a703a208b405486a9064a0b741b895e9049a4c1c166867708b60ba41288023038e08044bf86a71956276c05a85110a6215941ce899b07961d3c5d081650a110746116973d1956276c1a18510838f08b405486a9064a0b741b886772bd2093498382cd038e5cf412985c3043651e454a86050cea266c1de81d10a3625fc0c1845b111202d4174825113ca5d6c589838c83a302a435389db0a2102a60e887c501510c26bec837083a3276cb51824d03a21a7c17ad19906161434b2f40a985ba02a4174c0231c5605947a640a985ba231c983822d2e7a0aa412682cd13aa0a3405482e18e5602844468b4b2a922d0c4518a5e81530b74463824d260e2754116973d059a0a3417080a905cb0cbc01142e185ba231c126930713aa08b4b9e82cd051a17ec0118e5102ca3de216ec24d260e08b40df831f064a0d6c9a582d5a66a095a154c9d5069e0aa2169d6a7121e394c0c084928553491491e429f88c604fc8cc85312cbe144401386a10d4e0744358873c84ff036455f894284ef010417d858084cf15142748ac522a909961fe804e84c30e647db423f89b215b42398471005108ce1ad91d0843f5ac41cb83db0ad50846296852b009d016e02d9796816b02f405a8e44841f0c442b841fb867e0a2436f85aa82431ad4436886b10161d049d8812083e314bc3d441ef836206cc00785230d05015e2c7805719ad07a650f912b077e44ea0efc2ff04f60cdc1b8805f12a6136497983510b020a44096832523d6)) (q (ReplayFast.packedGroup 6 0x32cc1da94911282070a047c59d09e6122404780ab0a4e0adc17784db076a02ac27b8643035102aeb2584f5006602841e283770e56112c27c8bd512ca4f72047d64b09ea00cc36886f1011e02ac05083c506ee1cac22584f9087e072432a89650ab21cca055c4f709e6149c05591e50aca533a055c61f0c4a10e4b59858b01a60884254408f811e0d4426584f50066028c293836f0ad2159421c91e481470284395844b0392028a047c2a5149a0d841a984cb23fe0d841a9808f07d9022e238847323ca1894316861f2cbe122404a84f7074602ac04586a90b3e57dc26d40ab8c4a18b404596b309ce257a045c4fb12f2085c1db86a9038901a641785652e39019e060867714ed011602287af20e501160cc81871f3d00ce33480450c3e4794034856500665b9c033808b09ee13cc30d8621013a22a436785fb269e2ccc20b85c10762004a04ec08304ad022e03380450c3e01a48d091e50aca186c066964b01162dc45a485090476056c011408b8116019c022861f00d247942b28033264e095a045c067008a187c03491a123ca159406680a680d3011430f91e5019a019c01996e72c9612242a284ad09aa134c03995b92eb258dc034800f18e200ec1e5899b08b624942848c71016a284408b849d009e13341058d1a80d3186c310861f0cd222a42d9404580ce00ccb7386692c9612240349759008a4bdc26384d509a6025406696372b7259f42d9808b2c6e346c4b1809d0cd6054204ecf6f224e12748a4408b809e09048ab8f79093a44c2022c04500ce01a401985650cee1d5a022c0672c9601a4bac80330cd2146cb2f821f012a02dc132964b0066146cb8e809500d219a405b84f709e6019cb1b91e5011618b4b2f97592dce14a4007801303660af41bc80b3043607140228d9d0b520d441528543120d0256b2f848925ee134cafb856a80d3019c01982d480cf00ccb73964b0912474c28c80cd0c3e019c03984f3147a01a41e08bae80d319a4034838b012901a6a1f806902e21bc41ff40678912146430f866923a600ccb73856525ee131c26985b1019a003c4628c71031a1f52019c66901b612241778cb30192592c04e851907ee56ecaa780cd024e003c055939301c203ecb918565006606cc12184cf13b60ccc1ab8067086205340a789aa8487123438583d912b61b3c2f0885481f7049c244851905b61c14ac483d910aa06cc07d41ef88c60d5c8c9409d8192592c33480db0a360bbc65980cd2a9e01cc04e83e109ba170c0f78b7318a21b6431a82b483df18dc421837b089a0a7c5c040c98cd2036c24482ef0a32187c06681ef019201cc04e815f0d9e553c1f085930d6618dc1218543089a453a121c64f0a36553c12182eb0f1e16e45a840c983de592c33480db0a361224177851907ee0334aa79393024e56ec00780e10156170c0648ac3089a0d2c3c78d2d0d661ad43658c5c819318dc3278ac3089a2dd42dc959705722d4442c80c9232645a415d833906bd07beb25848905de14641fb954f055e07bc5b142afac9619a406d804f0a3613b20f7c543266656ec1d340338cd200cc5b0964b16e6553c06d80cd05de2e34196813b1702113478d901501de0cdc57540dbac96036a019c03305ba028206dd1d32bd2524406d81e080a70ccc2314033891209ec01982ef23a614640668438806709ecb258b7317020fa45c686bf05a2014c8f291d32d6610e42e18447083211cc3618701006606c4291405384f62e34b258b73091224f406682af08721a0c2b281b3036207bc28c84d328aa088c2039477175604e4164805315d50bbeaf49491095d0b765c686bf05a2592c5b9863d0e3a21843ec881b1702492422683e904d6102c047833300150b46296964b16e505ee0b896c0824b04940bd42c587ca2ff2156c18d032239e214fc6d905690a4e493840084c71ba42df40198032410212dd393071100fe01f8500819f033cbb840f9aab203e2129c09f17a908fe39c92670d4e1fa210cc337004500ce0648ba700662eac33187350d4e4c445b5863d0e760ce41a78a7108922d620ebc02d095d03260648bab0cd24de45d281d727ca544c5d48b9116f6172c29f838283af03245d58a710c6a0d3c5ac972515c60cdc1968022819303240eb8b590c9e18d42dc40c981921afc5c34213a8ee0b1a0ebcae3065e0ccc01140c983ae21648b48a710192084c5cd93df13162ea2109c7a314e1075ebbf855b0a4a2dac5cd964b01932e4431a97f510d61d044608b8680672dec0198b6b0a5a03245c881d717521ad44f941d780662dac0648b9103ae5134435874105de077c57141d7869a29c2064c0c917522f4c0198b6b0c7a14b42438339068a23a45ac403380661504b258b90806700cc5d4964b17222dec555886f10d61e343f09271230629c41a6830f16b21a9433082ad174905ae062813702d615b43e48244826f09ec0b58291018a2884192868302e2468416395bd09722ccc15882f6818b03141488255026e0b1c0eb86792d45075e007835b0b5a474209bc13700e251dc2314137826e04b41d191ea826f4884062825504ad032e17e82fb00810316148822d064a031445b91fb03ae032c2348780824b21ec757825b1d69031617e805f026e031418e82fd0b0204940968400826f0a4409b947b05fa0b1209bc29104260c9409b82fd0b0204b4254828b1f2a) (q (ReplayFast.packedGroup 6 0x26e2e586352ec20b040f3927111c2214c2a8866c80f71aa41a78742809b2d3c04d804d065e2bb403d81888153165c449800280f710fc03d8bc92b9e2f0400181df18f62f1a026c07b17922ee404d843f01522f1408c8bbf006207b429e920d10da49d43d3807b17921b7c5dc809b087e02a45e28119177e00c40f683a5009a170c1a58101098212fc34c84dd05c6060c37b8bc6823301ec5e485370a4a04f492d8bc710d61d049e1893715da08945e040a9815221648b48186815318d4054871f177e1a2c35a8119178d06265e28635030e21ac3a088c1009d061e03d857f179104f629b85a6813701ec5e480030692026c5e2807b179234b4027409b80f62f2400183491772196c36f866101362efc396886d10d6202c3a0804f15322f042ed87750b2e2f1c2c68aec8137198404d85bb178d026e03d8bc900060d2422a886d24ea00c40f68cb5009d01ee5a7807b03da4de421f8003177201be0f3865900dd01eea7d8bc5013601ec5e3409ba9f62f1404d91e50a361ad4bbf88630e8a00c45df8bb90fb6185203dc07b177e00c40f6804f0906046203dcbb90cd2151422984750006027c778807b266a32ca08cc04f027a1afc2958119179104f635f82790dce4f54576800327ca4de419c8b4f04b210fa08cc78f169d026e04d8119027a091208cc119013619a42b083f10fb6453a08cc6250a7214d49278bcc81371894927802d095e1cec1fb83f1023206cc1ab809b13b5059e0b381b30f9d059e23085f50aca059a0bed0351fe6062477e4167825a51dc28940819f16066481a407580ea166c063809b010214520a7c29d0546015c86d414da06a3e2c0cb8e8a80eb01d46974145a70a5dfc65e4137854e05f2090c693073e050a083d47101862752059c1350165035e083933513f5002603f80d700125eac56d814515be14fc03f80d700125eac56d8121026e05340a28adf029e23ec3768947138249320a7c07f01ae051400497ab262e2b7a0a6c0d700fe051400497ab15be1384090813715ce00b456d853f22a900260a280d700fe2b64579814d15f2053c2cc8008829f053457c807f024204dc0a2802d01ae2bcc2708ad9113a00ca0a6c14515e6053429f8aee829b01fc0a68af515b20514579810101ae4f5c3fb874100fe048409b80d72b2e03ec576414d828a2bcc06b807f09c2151429a97ee828b053403f86b50062091406b8c050a3e053c0a28af8829f09f4577414d80fe035c0188c05048a1ad4bd5851f029a2b9c13e8ada829b01fc0a2c12129f604da06bcadd15e20cf403f8121026e0534377828911f6035c0a28a5a829b01fc090813716362b74578828926f2296c4a383df1619048603f812108ca2b72090c07f029a2b64090881315e5048603f814d11a6233c56c86d30e521ad416c8031048a301428f96390a765db4309886f098a494431f878d079e06b409081eb0005053603f96d5029a00c48b38ae0829b1ca403f81372daa2b7c1a286d30a822b1c397413792122bf208bc71f10b245a4bfa857f172d03ee0f8824681d3087413a40e1866205aa06ad221286615d203ac0751e42059c70540258dca067200ec025003a035206dc76b0f29034e7fd814f1da610f4880405b8cc201042f3805a81931ef40808535027606aca7740b786a2017a055d2f3014212b417380b715c22b6419680aa816f4bcc0508635095a0cbc0558a6f16ae08c400840ad86ae008a055c02d051e4f941ab9435069e4de42ce83bb096102a6292872281470a1c1a2830c808731a46298bcd2f562dda010c02100361a4c0214069866601a204ac32d2df9023e99a80ac81174cd474983151d2101a607e84ae806700cc0eb4061804e018449c403181161224047803105de20bc03484d32dce167401984af012a003c1ab8361019a028c34183d9106d01a604782ef0116134c0349513011e00c4019964b095e017c04a97592c6e003c0d981b1080e03343418559149501a6047808b095e0bbc034803106a1023e045848923a614640398413001e276c01991d31966033424485190c4a187c0458073001e1a041ab8361011e5b9c051408f806600c424491d30a3232cc06686250c3e022c039800f0d0215641ab84130113553c2d04031811648c404491d32326118c1ab80308113022c2578089027e022c9c98094811304fc918808b006252bc17781b30362134c047858104ee0cc41d580890465023e045964b246200c4bac80e9011648c401882ef09a600cc18380cd001e5b9c02b808f07b2592cadc848909aa131c97b8a070b65023e34180a88117592c24484f5011e022c378805305de04fc0a084db143a0a5c38580c90d9d022e04780530156132c34e808f24620c1c27b84f309ea00ccb258489234204fc05b91e508be187c51e808b0ad2003cbac81b3057a09dc02b84392a82072417089048117592c2b8855d011607247b640b7811e0ccc2878565011e48c406691a101561aa418384f709e613d4019964b01a60a2c06d8137016d036e18381c9100e1e04b15866704720b2a069c27b17c2072440340ab811e13cc27a84890d3e014c0a080ab0e4e1c2c009831b2cbe017c2b2962b059e0db2064c333040d02ae24482ef09b613d404786cf0d3e48c427983b5233a597c0668565015602de27b84f30a4e11f4a3a828a8157199c8fe408f89e612242ce808f26f2) (ReplayFast.packedGroup 6 0x48d4a488719104616bc4274087801e095a042c00f264e553c12b406d80be02e41b7401f884e02cc00f8127036a0304042811d00da444c77b818f2061021600f8127036a030491f93a113e2553c0598085010e031c12285f10a9602c2063c087003e0d6c91f93a1024e0aac4f8954f084e57ec3f4810b09ca0742043c1e500b9021600f954f01661f4200fc0b3247e003c06380850fd2079429886a10d5e1a9c00f84910d1a021c08c8103083a048a081c1ef06b60b1c02e801f001e032cb278102823302140f2805d0fd21a84063835b0d4e1c5412281ef0a6a14e40214087810a14c4063800f0182192408c8086810b109c04240ddaab2055a063c0b3023a109c02f8aa317b502ce213835706c200d406381b508c2049c0f280dd0fd257ec0f7823f048a02cca3883a701eb14d429d854881bb499c06d9158818f0794035810b00d60d5c21380c701ea03743f488ec818f030421380c70d4e1fa402440c7818e030401a836106ae109c69787390fd257ec05982448267038c43340b38f9a0c5c0598280823b0794298811d0305048e1158caa823b003c06094710c92275404341198c4e51c41ab8caa822f1fa424881e5021a05d2040c0812049006ea57801b2e45035eaf081bc81971a0c38c811c817302e41aa800f01ad02e605c8355001e011205cc48906aa003c065851907ee496405c40cb86aa003c1998a85107900d602e8007006a2b12059c53b206a01d60c58ff280bb001ca1d402f8fd6445a003c1b3000e01740fc86f500ea159401881670ad2003c01d813508b6436c7ba811b005e248405989130e12086c8548711210606e47f8814f05ae072a017c03b0aca436c0b38f75023600ac2b4914d22b213f42a2919f026644fa003c03102ce01d42b285690a8a003c01d81350a0e001c1f283dd1242116c8ac914d21b63dd489f802f0412032a03ac0370aca15a4018816700ea084498880e7028605b41f94075aa6201d2065c11b233d00de0078036807700ec2b2800f03660d8402b80cb09e6059c01b81570e7a04260b6975901ce4c4207fc441038100ee641803b01f612aa05ecab9159e2a940ac8ab08077015c0b88361026a5014084835b022e02f401d9277274650cc515403b8f3600ea05ec2bf27964e8c09e403b826a501422d8683221a4464422815f017a0f3c10580a11faa00eca02845b01fe31e44a48e36822f116c0b886832a26045c8869119108a057c05e83cf0416028445c88bd1faa03fc139411782e20a949e58291098619dc4448a69069610aa084c3e5026a1c3c28540fb85fe015a070c1a7062100de1998036818732cc9bc8822812b53c439a4093865a07ea022c045028d02167f89159031a40ca03fc0310a0d01b60368e8703263b5a036c19b0322407a024c29b055a01b2019c7d7087d0076bc7886b06561ff4934918a802f005c199807f002e09ac19981c7009251c41b882df2d45005e04980170b0600740198d29176d00ce09d82270ca611ec31a82311961007660780c316bd005e04980e10066068400b885914622f9200bc0330342024c0708b5f002e02142cc8be4802f1f7400b809301c22d7c01981a1012a194c377801d01f609740f3843f2c622f5c1d0853908a6110a07dc1a116be0d1c5eb87dd0f0e194c04f853923d9005e0498033002e068203fc2e500fd025619b8017802e01fa019c0d5006601fc1978095004500ce06a809301c22d7c4b8896d04de09b4334829d066e00c4042802d04aa04047f6803306b63ef4091854705f23fd43d687b1042a1df4abe8faf289e3f6ca3c8fa481c30cb4466821900fd005e0d586690c6a0cbcb92852517ae14e400b409384d603841998093014a4e341a781a100fe464c15485250ce5038653a80030c6a0424144844f0d7e2aca061cd2d17c902961a780d481272b5c1178a74811705c40af4085811602140bc8cca810b021439588fb00f62fbc5cb97bb0f7e21940ce40858116024c0d0808502f2332c06a802d015a12ba045c08b0e5618d404280a51996045c35f8c90814b022c39580850126068401180d5012b0d5c0194085812602140d0408b812606840458085865e021403f408b812a2fbc09d808b0f3a332a045c08b034e024c0d083110cc603ecbe883eb023207b42968ef6812b022c0d3809303420c44070856f029654e4052408b812a332c04981a1157631a408c96fd17de0d34061808b0622052a061d433102a0d5c7644095957623ec03d8bef012a31a2049c0931575005e3958635002d024e049885923360c3c5f788630e8a45a43d18ccb2a5e1cac5e18c688127024c0ce8bee8127030c049807e818714940d44085810a069c63480c3199605e455d809517de5a8c09c884d1419030e6348337010a095406a834f06720d6ca198bef172e2aec08c832d044e5eec32f8e6d1d761eec16b87f8810b151406181ad066e0c441b6808519960d3c5f78119011e0cb4763408598d2196c0bc833704aa06b45cb91a710d6460cbdd8bef0522021438040c38342003c18880c3035b14ac64840c3801e0cdc12a80c30e0106a69c282b1197d0676b678c9081ab0734a8980d50aca035e06b883c81ab035493b9513019a01cc39c93e5030601ecb5683bb001e0e1c44481f7031328ac31140d581aa50cc03941878cf205d20c1c82b017104f61b686771455046655d809f18d1)))) (q (q (ReplayFast.packedGroup 6 0x28e076837d01462ce42a18b10814703b41be877f021e028c5fd8543179d043e28d852d2e5e30542a18c3c814704ec1be93c310b2466cbd380a3174503b60768af516522b841fa801081db04a43bf8ab7278621648cd80ed2f4e29ba085c513020f104c4ed40b3874227b4a4b854e80b719a4059400180b6000200cc0190001040e334828c81d705ac00040e983a60002006c00d0001038613d800081a32b3400040c98cd22532063c66912a103168ea8000818710e400040bda3f6000205dc173000102c626c800081535acc00040a18cd228ca04bc4790001024ea7d8000811f59c4000408da5e6000203dc8fb0001018e334860280c3179c00040558bca0002023c663000100f63218000806f11ac00040298cd217ea013c6830001009624881b680330cc4062400180021cac01480a10032323c0128027078a2f8c06a833926f2329c4c8811f02d20cac2e1824f1646165c650402780320c1c0e480250052323c000872b0d6a02840528caf02020d2c8b2886d10d61e9c3a088090ab62c8c02383310a5e0ac4b518c0104aa3fc4650813925ca058c3bd4025803200440148c8f014200945f1833d00a9009600c8029191e0004008872b0a6a00f443185250e8a45ca000c0a10032009ca848caf00020044b1c87b70079000601380530032009c0508029191e023c591832f2a1232bc1a58101027248d4aa8802500020444a3880e918b6196c3bd89d302ba21f2012c0192a1232bc0d38037036606c402b877b0e32157c012402780322ac40508061005200640318c5b261201bc0134061814200645f18caf00c2316a031c019191d01861dc93dc80ab0324bdd4029814200a40188019002232bcb1c886b0e8200f48b38be2807b006429293c3270a2c8c1588ca0805300c405997b1277a1cac918801917c62ac419d80310022089c41987bf10ca4ec4023972f0a36209a013c665194d009632a8ca68033006409d80630356009c0128019060e01ec031851f0d7e0cb401480eb176a0ddcbd382ff0f7e0cdc43282c30e4a076c3af402980320cb4031851f02de12ec3b44027804a006403d80630a3e2d2c60c81ab02760152012c06322ce006605081c90032018c3958267265d0066049807b00c6147c35f81c900320094b1c86df034a21ac93a8741025e02c2012c0630a3e33240d58024803301ec03184890dd61a7c00c80271832018c0d5851f0a8a1afc39088630eda1f1a013d1792c71006637584890d3e01ec031851f0d7e006401394492791009e31e832f160d006603d802708520062013c07b0cce1a9200cc07b064e023437584890d3e08b41c286490d4a018c2a28107004e1d0c192870b2482005409f965513aa0b3404c8061039e155c04b89d7075e264c0f196990052010410083cb126a043c093803d003226e405d874e812f1bac12d84d680c3287445d8262804f1a94193810700f6023437584890d3e08b41c283f100c6147c2a28299052e51a404b8099004e2874030838f14aa108401489a108123d6c18990cd05422c52046c6a505760a6414b8667020e119c0a0808c812701ec031851f0a8a1afc60685590a7658e436f886b27e21d0431c946717fe4e9405488e5063101ee031851f00f61cac9f28339002a0d3c05080b301260bb45f681c917aa094c241812f0dca040403787f70ffe10fc3a0877903aa068c5ff81a7126e1b1419380d115f102ce9f2834f0dce030c244882f26f2136c2ce89308127018c0498ab92356319a049c51f0d7e04bc0d787f70c121d0491b407b88a202cc049807b00c6151460286f50d7e2f54001854523b6027c02697e3266a3bcc0d58ac51d39024e04980b388a20722049c07b0142018c28f86d92f562fb408081ab0fcd01ee0318545180a1bd418381c9014248c4280807b069e1afc93b9423221e0d1c05e828514bd00761a2801c811f57d419882ff08c658dc043406380c6024c18381c9011e031c35f80b309061b7429580a106964fc49968639050a129c56440b380c6024c18381c9018e504c070409380c6031c050852b0126000c047c08f044e018c063834d1235023e03180c7016607240478bed281621ac3a080b081c302cc058c52b0d7e0514ba38882811f023c2958063018e02cc0e4865d016204e40509235020221cc0708fee811f018c063834d03fa21ac3a080b12a62565c0298bc480c702c405280b3020602c49bc8cc30a56035419c86bf17da0cb409d85cf0f122ae411382310c6218f431c81ed197a14bc1f895312622023c114838701ce1a846339675028605b404f93c11d5a10b4773826b0b4a018c2ca8ef88207040c05083f500064de45ea806f087d040e05280b0818f02cc66480b1018e0c1c0e48103052214ac1988ad5014209542319241068e04047f883110a1a3f441ad963701ad040e0638b4b01de14ac0598cc9090602c435f80a10dca0a1434d87f3094a137403440c78166332460683f50141021e0438370816700c4058c0b1065a2e7c36697a681632fdc0e4852b048a1afc1998b9f158202c40b88291056210346678cb70c720d1c9c686e527e23372058c22d166a0e149a94087802a017a042c58106a101ce27a8072802b0d540078015029251c420f884a802b003c1aa8015095e468403285bd0a5e2dc200ad32704f60d541ac800f010a005403285bd046e021ca4887c9048a) (ReplayFast.packedGroup 6 0x19dc00381b30362001407080b1008e15ac013850d00821644a4d83870de6335c33d8409054a034c02184310c4615040924055800a015c0588054800b015c018800500360174b1b80690002003428e406184222b4a002c0090062015c000829d003650d4b568677070e003c0d881b300ba58dc002845b005e0d5c1ad8023058e140c16186af052a01f422f82e9019a094410480b501ee088c10d80771112266c0f480432b0a07d4059810102ca3c2a017c02f0e9a3b740cb8fd480af00c402b801b0832083a02bc257246a006a02ac0090001014e4b38b68807700ec02f404d837e0e2c208404180c201540204047808e013439a86a9014a035402981b106ae0d6c00d82130001014e02680e126f202340498047012a12bc05d93a9145a28e428380d10262158c91082d304d2597c10f87010f0204dc24f804f080637cc2e38181030a373a026c01b018a0234122804d008e014c02b809700f61aa402581870f91012e1ab835b2c6e012a02bc08d048a013403d80e10d4e115c28883f10186033c0544053812648d2026c047249e0234280404b858e000200dc04b00a6000402b80490096015c1ab801b009a06340c88e7d004651c40a98dfc80af006c0268193031a015ca3880891fa9015e00d804d03260832026c04b009a553c02b83570fa1015e026954f00ae51c41d3405781da006a026c01b00ea445c0258357004605f400d815328e2393a00dc01b0096007c0189025206a02040cd95171d16038c033401b8096007c1ad835703de000401885852a96006c0a6404b8146007a024c35b06ae012a00fc01f02ea04cc0f2810c807301b400a828a803b003402f400b811a0b9c22e8000801300e40068015001651c4015822d010e00740048400803b0074015800d010e58ac9a58798807300ac006801d23260d9c992883c8057003407e4029a3865f64145402582ee1c0200ed6a3066a08b48e88015027e096c00e879904ae02fc005401dad4604fc116833523a20d6ca5788c6801b0cdc19980008013523c9a440018052007402b97d9000200341ab80250cee02dc015877f0be622cc04f85391d7e39841508008805700740568000804b003400e800106ae008c3bf923f005219dc2f988b30192576a006c01d00020d5c0118001003a0d5c00780290cee5f642f9800d0a5e0334bac804d13aa023c459809f089a397c0b28dd8801b000400e835700525f6439e801d021200a2000c029003a0e1c01c80250a36012406680d5036606c400797d9034e00ac0008b7d00190006193813901e2154c03280ef02de1dbc432806b19ae00042af840e80d71424013402b806a00aa032cab506822f9a015c67701aa003cbec80572bd200c415282610876046c015911700ca15f44cb81971f523f341248fb080cb01940358b830a822e32035c0ef00122b6430e80b080cb295c0778a6a8093007491f93a10052003cb5683870cee012406293e52a2649dc0f980c9076622240c4404980520074af48029003a009491f850d007200d419396ad027220dc06d806e807f31c40658199001900f6af482a5222e20dc06d4025803a01242138049003a00e401a80292fb20e1c33b856b007e00941f88210804b0354012816d054a03fa006c845004d000601e800d0001012600e8029070e19dc569803f98ca037c244845e8073037400ec073005200e400a801d00ca0074014838701e601c4b96827e803b01ac01f80ab0052095c00e80df292204140aa87c8807f00a420c80ab009201ac01f806b0139012601495b101ce039403580b9015e02ac024807f0d0e488404ec7c9003901fe91080a680e720f40148a85008901ae057804900d603345ce406b80e615b4095806b0f3101ce0148049015602bcb56856d0ae2143407c80a700fe01cc343958f013a004a03fc049015602bc2b680f9014e0b1403f40f98052005410140afaaa200a2055c0ab01c200a401e80df0eaa4d2c1b7804706a102ae16a8028809300a401ccb1f0af500a60558029004600e4a19835700923a2c0c98edc809306440cd9024807350cc0248057034e00a407c9011202e3a2401c800f006a08f4806902d032a097c10480af1f0e09c48d181270f2e3c7c102802b0a2e40a207cc029004650cc1ab80eda22e063c77e40498092030448f40498a26474c8ba86a10d4e1c441088048816f023405b40dd80ae017a014c0ab00ae00a4070832700be03e4353807b06a100a6055801f0366003c19380dd0b3a03e435086a709221224388822b0052092ca38851501da159c5f5402981f21a9caac89db049a275428a88a90ace0b3407b8103005103e6085851881bb001c0078057064e57ec06e81070a31037619380dc81db54c4026844d11650136196804c815703e4051886703ca0a4ca3881171091028e0518401095e00c49d440a3a8e20bca037c01d265e008c00e806f06ae459c88b834112c101be01180b9206a00740d5806f01460d5c88b80030cee097c77e40a3a65e0072037c15120810076037813b003a0df40518245011a4f9419c80ed1652043c588406f848a00741be8bcf17d22bd404680ab000618d4037843f11222fcc2bb80110a56120c44c410f95c218a452e40ed822a076200ec0a301da1b040878287003a1bf409d844f0c1a328c413410f97f6043c43587412e8e0042087d16516ad03b657a87c31671)) (q (ReplayFast.packedGroup 5 0xa499a80bd26960c0c012801b0006584c07480990a61000e0028007003200540058003000e11749bc8357001e0d8455e800102e248fc9d0817f00c600da001c003000e005422e8001009248fc00d86770022032403c4003800e003c0058003002e116a001c023002a1174196801f16a2006c003800f0db2005422e800102e2002c1228003013610fc376866501421a4c32b401f802a49dc005801508ba0914292832d00650056003923f0036005406495e9003d004e0158001010603040dd80132ef20b1a00fc677003e01e200ac0070056006caf48677084e0d4456940078036002c12280070356008433c800b000e09140d580150043007c834401582aa0782003c00702c2001c0268b6d173a095c02280d912b1001e0269471000e20f424b8256800f013400580070b79002e0068015010e005400582ff2346470c0ee40158016005409691cf0dce1a3200ac02b06a20082005c01501f6017c00a802b000203ec0058084804303ec02f4015802a14c42de4015909616f40118027002a584c2868020802b000400e831d002a32aa013c0230b7a007c018884b0a1a57d401340318836108c465402785fe5ab4163803501ae0394bcc808b033e1ab4b0484848043021c17f8001003a0c6c00a87050041002e02d800a804b009416940219692056c284401f8042111c00f8027048a1f249dc959d0062022c15940318002235401c4027806200842238027003a0002013c01f0002009c9a58038804f007c18a831b0a1a021c00a87050226009a018c021001a00c201ac0d700fa020c67040218042004401a83570056000402e801f2d5a58dc02583810a3a01f4122802301ea024201ac021002200ac91f805d003e5ab4286803c805b007c03e808303fd00860088489005648fc010801f2d5a57a441b402180560d4401a4011888e011c22e8011005a1bbcb97848900020a0c01082f109b651541eb805b2b99008637783f1008e1174000817100420df48b887c9157a468400081712b6205b4a488235024100b6023802d08ba002c122845309c6014402140118a62011c01d801108b2013a01dc04708ba016401f803b091205ec4ce85130d8e04e431a935e8077011c22e8059005a00ec122863527b6205cb92899c807f0ce4ba6803b27ca091201dc04708ba01640168459018e013c26f84831462147c35f8db910be222c029401d8012007401d800d06d900ee8c9803b00da4d2c40f403ba64e464a01ac0350075007607d801c806f00fc013403185fe021a00cc15523d5001e0048abe800b015c00d8677000a011c02a803118ca001c2b3803700320d44030400780aa00c40b880570036) (q (ReplayFast.packedGroup 1 0xd440164001803657a400081430026039c06c80d706b600ba004c00706a2011400d934b00da0d44003c0090006006c00e831501d60c74002803901c2) (ReplayFast.packedGroup 0 0x4003802b0003000c02380090006006caf496ad008e003400296370002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34647 : (runProg 6 (evenMask 217) (s34647,get4 s34647 0) p34647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h87 h91 h96 h103 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s34647 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7303,(R u1 Z6 1)⟩,⟨(R u4 Z980 4),Z4605,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z5574,Z1939,Z1939⟩,⟨Z2716,Z6769,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z208 65),Z3954,Z7550,(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R Z5228 u87 87),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,(R Z5746 u103 103),Z2083,Z2083⟩,⟨(R Z2909 u128 128),Z6923,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4304,Z7776,(R u15 Z512 15)⟩,⟨(R u96 Z1438 96),(R Z5353 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2289 u106 106),Z5986,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3078 u64 64),Z7037,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4475 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1712,(R (R Z5463 u91 91) u103 103),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6410,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z7181,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7367 u111 111),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z4673,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,(R Z5663 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z6814,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4212 u87 87) u103 103),(R (R Z7604 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R (R Z5262 u87 87) u103 103),Z1300,Z1300⟩,⟨Z2157,(R Z5775 u106 106),Z2157,Z2157⟩,⟨(R u121 Z2933 121),Z6953,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4334 u91 91),Z7803,(R u4 Z564 4)⟩,⟨(R Z1496 u125 125),(R Z5377 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u14 Z2361 14),Z6114,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7067 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4517 u103 103),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1765,(R Z5491 u91 91),Z1765,Z1765⟩,⟨Z2611,(R (R Z6566 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3570,Z7204,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R Z7431 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1115 86),Z4707,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2001,Z5694,Z2001,Z2001⟩,⟨(R u117 Z2782 117),Z6867,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4241 u87 87),(R (R Z7684 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1334,(R Z5294 u87 87),Z1334,Z1334⟩,⟨Z2215,Z5806,Z2215,Z2215⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6990,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u109 Z645 109),Z4373,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u109 Z645 109)⟩,⟨(R u15 Z1567 15),Z5407,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2420 15),Z6214,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3331,(R (R Z7106 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R Z4550 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5526,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R (R Z6686 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3613,Z7250,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R Z7471 u111 111),(R u68 Z163 68)⟩,⟨Z1146,(R Z5205 u87 87),Z1146,Z1146⟩,⟨Z2053,(R Z5718 u103 103),Z2053,Z2053⟩,⟨(R u117 Z2833 117),(R Z6898 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4274 u106 106),Z7735,(R u65 Z427 65)⟩,⟨Z1363,(R Z5320 u91 91),Z1363,Z1363⟩,⟨Z2245,Z5853,Z2245,Z2245⟩,⟨(R u57 Z3013 57),Z7010,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4398,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1644 96),(R Z5430 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2480 u64 64),Z6310,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3422,(R Z7149 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z924,(R Z4577 u106 106),Z924,Z924⟩,⟨(R u68 Z1862 68),(R Z5546 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2696,Z6733,Z2696,Z2696⟩,⟨Z3684,Z7276,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R Z7331 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4612,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,Z5580,Z1947,Z1947⟩,⟨(R u53 Z2722 53),(R Z6776 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4190 u87 87),Z7567,(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R Z5232 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5754 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2916 57),(R Z6929 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4313 u91 91),Z7783,(R Z543 u91 91)⟩,⟨Z1450,Z5360,Z1450,Z1450⟩,⟨Z2293,(R Z6018 u111 111),Z2293,Z2293⟩,⟨Z3092,Z7044,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z716 15),Z4490,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1734,(R (R Z5469 u91 91) u106 106),Z1734,Z1734⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,⟨Z3538,Z7186,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,(R Z7385 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z4682,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1973,(R Z5668 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R Z6836 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R Z4217 u87 87),(R (R Z7629 u64 64) u128 128),Z334⟩,⟨Z1311,(R (R Z5267 u87 87) u103 103),Z1311,Z1311⟩,⟨Z2161,(R Z5780 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2938 121),Z6962,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4349 u91 91),Z7810,(R u68 Z580 68)⟩,⟨(R u14 Z1506 14),Z5383,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u14 Z2366 14),Z6130,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3211,Z7076,Z3211,Z3211⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4530 u103 103),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1789,(R Z5496 u91 91),Z1789,Z1789⟩,⟨Z2635,Z6634,Z2635,Z2635⟩,⟨Z3577,Z7218,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,Z7449,(R u4 Z145 4)⟩,⟨(R u86 Z1121 86),Z4717,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2031,Z5699,Z2031,Z2031⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6878 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4252 u87 87),(R (R Z7696 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1338,(R Z5299 u87 87),Z1338,Z1338⟩,⟨Z2224,Z5813,Z2224,Z2224⟩,⟨(R u121 Z2974 121),(R Z6998 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4378 u103 103),(R (R Z7836 u64 64) u128 128),(R u14 Z655 14)⟩,⟨Z1571,Z5412,Z1571,Z1571⟩,⟨Z2458,(R (R Z6230 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3341,Z7122,Z3341,Z3341⟩⟩,⟨⟨Z873,(R Z4563 u106 106),Z873,Z873⟩,⟨(R u4 Z1833 4),Z5531,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2670,Z2670⟩,⟨Z3641,(R (R Z7256 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R (R Z7478 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1155,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1155,Z1155⟩,⟨Z2068,(R Z5722 u103 103),Z2068,Z2068⟩,⟨Z2859,Z6904,Z2859,Z2859⟩⟩,⟨⟨Z436,Z4288,(R (R Z7747 u64 64) u128 128),Z436⟩,⟨Z1396,(R Z5324 u91 91),Z1396,Z1396⟩,⟨Z2254,Z5859,Z2254,Z2254⟩,⟨(R u121 Z3027 121),(R Z7019 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4406,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5447 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2498,Z6330,Z2498,Z2498⟩,⟨Z3451,(R (R Z7157 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z938,(R Z4585 u106 106),Z938,Z938⟩,⟨(R u53 Z1874 53),Z5552,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z6740,Z2700,Z2700⟩,⟨Z3696,(R (R Z7282 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7350 u111 111),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4651,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R (R Z5653 u103 103) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2728 53),Z6784,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4197 u87 87),Z7578,(R u14 Z237 14)⟩,⟨(R u121 Z1268 121),(R Z5249 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5758 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2921 57),Z6936,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4322 u91 91),(R (R Z7790 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1472 u61 61),(R Z5366 u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6034,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3099 u128 128),(R Z7050 u111 111),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),Z4498,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1741,(R Z5475 u91 91),Z1741,Z1741⟩,⟨Z2600,(R (R Z6490 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3543,Z7192,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R Z7392 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1978,Z5675,Z1978,Z1978⟩,⟨Z2753,(R (R Z6847 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z4229 u87 87),(R (R Z7642 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1316,(R (R Z5273 u87 87) u106 106),Z1316,Z1316⟩,⟨Z2194,(R Z5787 u106 106),Z2194,Z2194⟩,⟨(R (R u121 Z2945 121) u125 125),Z6969,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4355 u91 91),(R (R Z7817 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5397,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6154,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7086,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4536 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1805,(R Z5502 u91 91),Z1805,Z1805⟩,⟨Z2646,Z6654,Z2646,Z2646⟩,⟨Z3585,Z7229,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3861,(R Z7458 u111 111),(R u4 Z150 4)⟩,⟨(R u86 Z1125 86),Z4725,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2036,Z5706,Z2036,Z2036⟩,⟨(R u53 Z2809 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R (R Z7704 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1344,(R Z5306 u87 87),Z1344,Z1344⟩,⟨(R Z2236 u111 111),Z5840,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2999,Z7002,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z659 14),Z4385,(R (R Z7842 u64 64) u128 128),(R u14 Z659 14)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5420 u91 91) u103 103),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2465,Z6266,Z2465,Z2465⟩,⟨Z3355,Z7133,Z3355,Z3355⟩⟩,⟨⟨(R u86 Z895 86),(R Z4567 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1838 4),(R Z5536 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6716,Z2677,Z2677⟩,⟨Z3647,(R Z7262 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R (R Z7485 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5216 u87 87) u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2073,(R Z5735 u103 103),Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z6909,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z464,Z4293,(R (R Z7758 u64 64) u128 128),Z464⟩,⟨Z1410,(R Z5330 u106 106),Z1410,Z1410⟩,⟨Z2267,Z5867,Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R (R Z7026 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4411,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5451 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6346 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3460,(R (R Z7166 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R Z966 u87 87),Z4593,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5558,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2705,(R (R Z6747 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3712,(R (R Z7289 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R (R Z7361 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4663,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,(R Z5658 u103 103),Z1963,Z1963⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6792 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4206 u87 87),Z7588,(R u86 Z270 86)⟩,⟨(R u121 Z1280 121),(R Z5255 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,(R Z5770 u106 106),Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z6941,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4329 u91 91) u106 106),(R (R Z7796 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1484,(R Z5372 u103 103),Z1484,Z1484⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z6098 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3103 u128 128),Z7061,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4511,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1761,(R Z5480 u91 91),Z1761,Z1761⟩,⟨Z2607,Z6542,Z2607,Z2607⟩,⟨Z3563,Z7197,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3828,Z7405,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1108 86),Z4697,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1988,Z5687,Z1988,Z1988⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6859,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4237 u87 87),(R (R Z7666 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1327,(R Z5281 u87 87),Z1327,Z1327⟩,⟨Z2210,Z5801,Z2210,Z2210⟩,⟨(R u57 Z2949 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z599,(R Z4365 u91 91),(R Z7824 u111 111),Z599⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨(R u15 Z2410 15),Z6174,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7091,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4541 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u103 103),(R Z5521 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2659,Z6673,Z2659,Z2659⟩,⟨Z3593,Z7242,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3873,(R Z7465 u111 111),(R u68 Z159 68)⟩,⟨Z1130,(R Z5194 u87 87),Z1130,Z1130⟩,⟨Z2044,(R (R Z5712 u103 103) u106 106),Z2044,Z2044⟩,⟨(R u53 Z2819 53),Z6888,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4269 u103 103),(R Z7727 u111 111),(R u65 Z418 65)⟩,⟨Z1352,(R Z5313 u91 91),Z1352,Z1352⟩,⟨(R Z2240 u111 111),Z5846,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3003 57),(R Z7006 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4394,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u14 Z663 14)⟩,⟨(R u96 Z1637 96),(R Z5425 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2475 u64 64),(R Z6282 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3413,Z7141,Z3413,Z3413⟩⟩,⟨⟨(R u86 Z903 86),(R Z4572 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),(R Z5541 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6725,Z2681,Z2681⟩,⟨Z3675,(R Z7269 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,(R Z3930 u103 103),Z7513,Z175⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5223 u87 87),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2079 u103 103),(R Z5740 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2904,Z6913,Z2904,Z2904⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4299,(R (R Z7765 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),Z5336,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,Z5966,Z2276,Z2276⟩,⟨(R Z3073 u64 64),Z7032,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4469 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),(R (R Z5457 u91 91) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6374,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,(R (R Z7172 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z970,Z4599,Z970,Z970⟩,⟨Z1924,Z5569,Z1924,Z1924⟩,⟨Z2710,Z6760,Z2710,Z2710⟩,⟨Z3719,Z7298,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R Z7304 u111 111),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4606,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨Z2717,Z6772,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z212 65),Z3958,(R (R Z7563 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1235,(R Z5229 u87 87),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z5747 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u128 128),Z6924,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z517,Z4309,Z7778,Z517⟩,⟨(R u96 Z1439 96),Z5354,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2290 u106 106),Z5990,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3086,Z7038,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z713 15),(R Z4476 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1724,(R (R Z5464 u91 91) u106 106),Z1724,Z1724⟩,⟨Z2560,Z6414,Z2560,Z2560⟩,⟨Z3501,Z7183,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7368,(R u65 Z32 65)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨Z1970,(R Z5665 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z6823,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4213 u87 87) u106 106),(R (R Z7617 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1302,(R (R Z5263 u87 87) u103 103),Z1302,Z1302⟩,⟨Z2158,(R Z5776 u106 106),Z2158,Z2158⟩,⟨(R u121 Z2934 121),Z6957,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4342 u91 91),(R Z7805 u111 111),(R u4 Z566 4)⟩,⟨(R Z1497 u125 125),(R Z5378 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2362 62),Z6118,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7071,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4520 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1771,(R Z5493 u91 91),Z1771,Z1771⟩,⟨Z2613,(R (R Z6598 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3572,Z7205,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1116 86),Z4708,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2002,Z5695,Z2002,Z2002⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6868 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4242 u87 87),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 Z366 68)⟩,⟨Z1335,(R Z5295 u87 87),Z1335,Z1335⟩,⟨Z2217,Z5807,Z2217,Z2217⟩,⟨(R u57 Z2954 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4374,(R (R Z7832 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1568,Z5408,Z1568,Z1568⟩,⟨(R u15 Z2421 15),Z6218,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3335,Z7112,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z851 65),(R Z4552 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z5527,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6694,Z2666,Z2666⟩,⟨Z3620,Z7252,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,Z7472,(R u68 Z164 68)⟩,⟨Z1151,(R Z5207 u87 87),Z1151,Z1151⟩,⟨Z2055,(R Z5719 u103 103),Z2055,Z2055⟩,⟨(R u117 Z2834 117),Z6899,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u106 106),(R Z7738 u111 111),(R u65 Z428 65)⟩,⟨Z1364,(R Z5321 u91 91),Z1364,Z1364⟩,⟨Z2248,Z5854,Z2248,Z2248⟩,⟨(R u57 Z3014 57),(R Z7013 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4402,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1646 96),(R (R Z5443 u91 91) u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2491,Z6318,Z2491,Z2491⟩,⟨Z3424,(R (R Z7151 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z926,(R Z4578 u106 106),Z926,Z926⟩,⟨(R u68 Z1863 68),(R Z5547 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z6734,Z2697,Z2697⟩,⟨Z3686,(R (R Z7277 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7334,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z4617,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z5581,Z1948,Z1948⟩,⟨(R u53 Z2724 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4193 u87 87) u91 91),(R Z7575 u111 111),(R u65 Z219 65)⟩,⟨(R u57 Z1250 57),(R Z5234 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),(R Z5755 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4314 u91 91),(R Z7784 u111 111),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1469 u61 61),Z5362,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2294 u106 106),Z6022,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3093,Z7046,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z717 15),Z4492,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1735,(R (R Z5470 u91 91) u106 106),Z1735,Z1735⟩,⟨Z2584,(R (R Z6446 u64 64) u128 128),Z2584,Z2584⟩,⟨Z3539,(R (R Z7187 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R (R Z7387 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4683,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1974,(R Z5669 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2748 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4218 u87 87),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u4 Z335 4)⟩,⟨Z1312,(R (R Z5268 u87 87) u106 106),Z1312,Z1312⟩,⟨Z2162,(R Z5782 u106 106),Z2162,Z2162⟩,⟨(R u121 Z2942 121),Z6963,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4350 u91 91),(R (R Z7811 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u62 Z1507 62),Z5386,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6142,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7078,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4532 u103 103),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1793,(R Z5498 u91 91),Z1793,Z1793⟩,⟨Z2637,Z6638,Z2637,Z2637⟩,⟨Z3579,Z7220,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R Z7450 u111 111),(R u4 Z147 4)⟩,⟨(R u86 Z1122 86),Z4718,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2032,Z5701,Z2032,Z2032⟩,⟨Z2806,Z6879,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R Z4253 u91 91),Z7699,(R u68 Z373 68)⟩,⟨Z1339,(R Z5300 u87 87),Z1339,Z1339⟩,⟨Z2225,Z5815,Z2225,Z2225⟩,⟨(R u121 Z2976 121),Z6999,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4380 u103 103),(R Z7837 u111 111),(R u14 Z656 14)⟩,⟨(R u15 Z1572 15),Z5414,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2459,Z6234,Z2459,Z2459⟩,⟨Z3351,(R Z7125 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R Z885 u22 22),(R Z4564 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1834 4),(R (R Z5532 u103 103) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,(R (R Z6710 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3642,Z7259,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R Z7480 u111 111),(R u68 Z168 68)⟩,⟨Z1182,(R (R (R Z5212 u87 87) u91 91) u106 106),Z1182,Z1182⟩,⟨Z2070,(R Z5724 u103 103),Z2070,Z2070⟩,⟨Z2878,Z6906,Z2878,Z2878⟩⟩,⟨⟨Z440,Z4289,Z7749,Z440⟩,⟨Z1398,(R Z5326 u91 91),Z1398,Z1398⟩,⟨Z2256,Z5861,Z2256,Z2256⟩,⟨(R u121 Z3028 121),(R (R Z7021 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4408,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5448 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6334,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3454,Z7159,Z3454,Z3454⟩⟩,⟨⟨Z940,(R Z4586 u106 106),Z940,Z940⟩,⟨(R u53 Z1883 53),Z5554,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2701,Z6742,Z2701,Z2701⟩,⟨Z3707,(R Z7284 u111 111),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7352 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4653,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,(R Z5654 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z6787,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4198 u87 87),Z7582,(R u14 Z243 14)⟩,⟨(R u121 Z1270 121),(R Z5251 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,(R Z5760 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2922 57),Z6937,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4325 u91 91) u103 103),(R Z7791 u111 111),(R u4 Z551 4)⟩,⟨(R Z1473 u61 61),(R Z5367 u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6062,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3100 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),Z4501,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1744,(R Z5476 u91 91),Z1744,Z1744⟩,⟨Z2601,Z6494,Z2601,Z2601⟩,⟨Z3547,Z7193,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R (R Z7394 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4693,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1982,Z5676,Z1982,Z1982⟩,⟨(R u53 Z2754 53),Z6852,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4230 u87 87),(R (R Z7651 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1319,(R (R Z5274 u87 87) u106 106),Z1319,Z1319⟩,⟨Z2196,Z5796,Z2196,Z2196⟩,⟨Z2946,(R (R Z6970 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R Z4356 u91 91),Z7819,(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5398,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2406,(R Z6158 u111 111),Z2406,Z2406⟩,⟨(R Z3237 u61 61),Z7087,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4537 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1813 u103 103),(R Z5503 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,(R Z6662 u111 111),Z2647,Z2647⟩,⟨Z3586,(R (R Z7237 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3862,(R (R Z7460 u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u86 Z1126 86),Z4726,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2038,(R (R Z5708 u103 103) u106 106),Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6884,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z384,Z4259,(R (R Z7711 u64 64) u128 128),Z384⟩,⟨Z1346,(R Z5307 u87 87),Z1346,Z1346⟩,⟨(R Z2237 u111 111),Z5842,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3000 57),Z7003,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4386,(R (R Z7845 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R u96 Z1633 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2467,Z6270,Z2467,Z2467⟩,⟨Z3357,(R Z7134 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u86 Z897 86),(R Z4568 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1848 68),(R Z5537 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6719,Z2678,Z2678⟩,⟨Z3651,Z7263,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R (R Z5218 u87 87) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R Z5737 u103 103),Z2076,Z2076⟩,⟨Z2895,Z6910,Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),Z4294,(R Z7760 u111 111),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),Z5331,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,Z5870,Z2273,Z2273⟩,⟨(R Z3050 u91 91),(R Z7028 u111 111),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z677 14),Z4417,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u1 Z1663 1),(R Z5453 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6350,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3462,(R Z7167 u111 111),Z3462,Z3462⟩⟩,⟨⟨(R Z967 u91 91),Z4595,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),Z5566,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,Z6749,Z2706,Z2706⟩,⟨Z3713,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,Z7364,(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4664,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1964,(R Z5659 u103 103),Z1964,Z1964⟩,⟨(R u117 Z2737 117),Z6800,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4209 u87 87) u103 103),(R (R Z7596 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),(R Z5257 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2149,(R Z5771 u106 106),Z2149,Z2149⟩,⟨(R (R u57 Z2929 57) u61 61),Z6942,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4330 u91 91) u106 106),Z7797,(R u4 Z560 4)⟩,⟨Z1485,(R Z5373 u106 106),Z1485,Z1485⟩,⟨Z2348,Z6102,Z2348,Z2348⟩,⟨(R Z3104 u128 128),Z7062,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4512,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1762 u106 106),(R Z5488 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,Z6546,Z2608,Z2608⟩,⟨Z3564,Z7198,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3829,Z7412,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1110 86),Z4698,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1990,Z5690,Z1990,Z1990⟩,⟨(R u53 Z2759 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4238 u87 87),(R Z7675 u111 111),(R u4 Z352 4)⟩,⟨Z1328,(R Z5282 u87 87),Z1328,Z1328⟩,⟨Z2212,Z5802,Z2212,Z2212⟩,⟨(R u57 Z2950 57),Z6982,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4366 u91 91),(R (R Z7826 u64 64) u128 128),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1564,Z5403,Z1564,Z1564⟩,⟨(R u15 Z2411 15),Z6182,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7096,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4543 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1817 u103 103),(R Z5522 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2660,Z6674,Z2660,Z2660⟩,⟨Z3594,(R Z7245 u111 111),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,Z7466,(R u68 Z160 68)⟩,⟨Z1134,(R (R Z5198 u87 87) u106 106),Z1134,Z1134⟩,⟨Z2045,(R (R Z5713 u103 103) u106 106),Z2045,Z2045⟩,⟨(R u53 Z2820 53),Z6891,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4270 u103 103),(R (R Z7729 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1355,(R (R Z5316 u91 91) u103 103),Z1355,Z1355⟩,⟨(R Z2241 u111 111),Z5847,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3010 57),Z7007,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4395,(R (R Z7851 u64 64) u128 128),(R u14 Z664 14)⟩,⟨(R u96 Z1638 96),(R Z5426 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2476,Z6286,Z2476,Z2476⟩,⟨Z3417,(R Z7142 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u86 Z908 86),(R Z4573 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1857 68),(R Z5542 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,(R Z6728 u111 111),Z2693,Z2693⟩,⟨Z3677,(R (R Z7271 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3934 u106 106),Z7522,(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5224 u87 87) u103 103),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2080 u103 103),(R Z5742 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2906 u128 128),(R Z6914 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4301,(R (R (R Z7767 u64 64) u111 111) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),Z5337,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,Z5970,Z2278,Z2278⟩,⟨(R Z3074 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4472 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1698 65),(R (R Z5458 u91 91) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6394,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,Z7173,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z973 4),Z4601,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1929,Z5571,Z1929,Z1929⟩,⟨Z2713,(R Z6761 u111 111),Z2713,Z2713⟩,⟨Z3721,Z7299,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R (R Z7306 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),Z4608,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,Z5577,Z1945,Z1945⟩,⟨Z2718,Z6773,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z213 65),Z3970,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R Z5230 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),(R Z5749 u103 103),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2911 u128 128),Z6927,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4310,(R Z7779 u111 111),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1444 u91 91),Z5356,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2291 u106 106),Z6006,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3087,Z7042,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z714 15),Z4477,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1726,(R (R Z5466 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2576,Z6422,Z2576,Z2576⟩,⟨Z3505,Z7184,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R (R Z7369 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1023,Z4677,Z1023,Z1023⟩,⟨Z1971,(R Z5666 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4214 u87 87) u106 106),(R (R Z7622 u64 64) u128 128),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1305,(R (R Z5264 u87 87) u103 103),Z1305,Z1305⟩,⟨Z2159,(R Z5778 u106 106),Z2159,Z2159⟩,⟨(R u121 Z2936 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4345 u91 91),Z7806,(R u68 Z574 68)⟩,⟨(R Z1498 u125 125),(R Z5379 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6122,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7072,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4528 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,(R Z5494 u91 91),Z1782,Z1782⟩,⟨Z2623,(R (R Z6626 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3574,(R (R Z7214 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,(R Z7441 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1118 86),Z4710,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2003,Z5697,Z2003,Z2003⟩,⟨(R u117 Z2785 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4249 u87 87),(R (R Z7687 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1336,(R Z5297 u87 87),Z1336,Z1336⟩,⟨Z2219,Z5810,Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6992,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4376,(R Z7834 u111 111),(R u14 Z653 14)⟩,⟨(R u15 Z1569 15),Z5409,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2454,(R Z6221 u111 111),Z2454,Z2454⟩,⟨Z3337,(R (R Z7117 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z859,(R Z4553 u106 106),Z859,Z859⟩,⟨(R u4 Z1828 4),Z5528,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R (R Z6697 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3633,Z7253,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R (R Z7473 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1153,(R (R Z5208 u87 87) u91 91),Z1153,Z1153⟩,⟨Z2056,(R Z5720 u103 103),Z2056,Z2056⟩,⟨(R u117 Z2843 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4276 u106 106),(R (R Z7740 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1367,(R Z5322 u91 91),Z1367,Z1367⟩,⟨Z2250,Z5856,Z2250,Z2250⟩,⟨(R u57 Z3015 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4404,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1649 96),(R (R Z5444 u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z6322,Z2493,Z2493⟩,⟨Z3427,(R Z7155 u111 111),Z3427,Z3427⟩⟩,⟨⟨Z932,(R Z4579 u106 106),Z932,Z932⟩,⟨(R u68 Z1864 68),(R Z5548 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,Z6738,Z2698,Z2698⟩,⟨Z3691,Z7279,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7340 u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z4619,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1949,Z5583,Z1949,Z1949⟩,⟨(R u53 Z2725 53),Z6781,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,(R (R Z4194 u87 87) u91 91),Z7576,Z225⟩,⟨(R u57 Z1253 57),(R (R Z5247 u87 87) u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R Z5756 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),Z6934,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4316 u91 91),(R (R Z7786 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1470 u61 61),(R (R Z5363 u103 103) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u109 Z2328 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3094,Z7047,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z718 15),Z4493,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1736,(R (R Z5472 u91 91) u106 106),Z1736,Z1736⟩,⟨Z2585,Z6454,Z2585,Z2585⟩,⟨Z3540,Z7190,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R Z7389 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4689,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1975,(R Z5671 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z6844,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4220 u87 87),(R (R Z7632 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1313,(R (R Z5270 u87 87) u106 106),Z1313,Z1313⟩,⟨Z2189,(R Z5783 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z6967,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4353 u91 91),(R (R Z7814 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5387,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6146,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7079 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4533 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1794,(R Z5499 u91 91),Z1794,Z1794⟩,⟨Z2639,(R Z6642 u111 111),Z2639,Z2639⟩,⟨Z3582,Z7221,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3859,(R (R Z7452 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1123 86),Z4719,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2033,Z5702,Z2033,Z2033⟩,⟨(R u53 Z2807 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4254 u91 91),Z7701,(R u68 Z377 68)⟩,⟨Z1340,(R Z5302 u87 87),Z1340,Z1340⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4382 u106 106),(R (R Z7839 u64 64) u128 128),(R u14 Z657 14)⟩,⟨(R u15 Z1573 15),Z5416,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2461,Z6250,Z2461,Z2461⟩,⟨Z3352,(R (R Z7127 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z888,(R Z4565 u106 106),Z888,Z888⟩,⟨(R u4 Z1836 4),(R Z5533 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z6713,Z2674,Z2674⟩,⟨Z3644,Z7260,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R (R Z7482 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1189,(R (R Z5213 u87 87) u91 91),Z1189,Z1189⟩,⟨Z2071,(R Z5732 u103 103),Z2071,Z2071⟩,⟨(R Z2880 u64 64),Z6907,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4290,(R Z7751 u111 111),(R u14 Z453 14)⟩,⟨Z1403,Z5328,Z1403,Z1403⟩,⟨Z2258,Z5863,Z2258,Z2258⟩,⟨(R u121 Z3036 121),Z7023,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z674 14),Z4409,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5449 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2502 u111 111),(R Z6338 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3456,(R Z7160 u111 111),Z3456,Z3456⟩⟩,⟨⟨Z941,(R Z4587 u106 106),Z941,Z941⟩,⟨(R u53 Z1887 53),Z5555,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2703,Z6744,Z2703,Z2703⟩,⟨Z3708,(R (R Z7286 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7356,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4661,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,(R Z5656 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z6789,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4200 u87 87),Z7586,(R Z251 u22 22)⟩,⟨(R u121 Z1271 121),(R Z5252 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R Z5768 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2926 57),Z6938,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4326 u91 91) u103 103),(R (R Z7793 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1476,(R Z5369 u103 103),Z1476,Z1476⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6078,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3101 u128 128),Z7053,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4509,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1750,(R Z5477 u91 91),Z1750,Z1750⟩,⟨Z2602,(R (R Z6530 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3548,Z7194,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1103 86),Z4694,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1984,Z5677,Z1984,Z1984⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6853 u111 111),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4233 u87 87),(R Z7657 u111 111),(R u4 Z346 4)⟩,⟨Z1325,(R (R Z5276 u87 87) u106 106),Z1325,Z1325⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6979 u111 111),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4357 u91 91),(R Z7820 u111 111),(R u68 Z590 68)⟩,⟨(R u86 Z1531 86),Z5399,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u15 Z2408 15),Z6162,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7088,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4538 u103 103),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1814 u103 103),(R Z5505 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,Z6666,Z2649,Z2649⟩,⟨Z3589,Z7238,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,Z7461,(R u4 Z157 4)⟩,⟨(R u86 Z1127 86),Z4727,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2040,(R (R Z5710 u103 103) u106 106),Z2040,Z2040⟩,⟨(R u53 Z2817 53),Z6885,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4265,(R (R Z7722 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1347,(R Z5309 u87 87),Z1347,Z1347⟩,⟨(R Z2238 u111 111),Z5843,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),Z7004,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4388,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u14 Z661 14)⟩,⟨(R u96 Z1634 96),(R Z5422 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2469,Z6274,Z2469,Z2469⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩,⟨⟨Z899,(R Z4569 u106 106),Z899,Z899⟩,⟨(R u68 Z1851 68),(R Z5538 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z6722,Z2679,Z2679⟩,⟨Z3671,(R (R Z7264 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3906 u87 87),(R (R Z7488 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5219 u87 87) u91 91),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2077 u103 103),(R Z5738 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2897,Z6911,Z2897,Z2897⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4297,(R (R Z7762 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1418,Z5333,Z1418,Z1418⟩,⟨Z2274,Z5958,Z2274,Z2274⟩,⟨Z3052,(R (R Z7030 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z706 15),Z4418,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),Z6362,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3463,(R (R Z7169 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4596,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5567,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2707,Z6755,Z2707,Z2707⟩,⟨Z3716,(R (R Z7292 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,Z7365,(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R Z5660 u103 103),Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z6802,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R (R Z4210 u87 87) u103 103),Z7599,Z281⟩,⟨Z1288,(R (R (R Z5258 u87 87) u103 103) u106 106),Z1288,Z1288⟩,⟨Z2151,(R Z5773 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R Z6943 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4332 u91 91) u106 106),(R Z7800 u111 111),(R u4 Z561 4)⟩,⟨Z1487,(R Z5375 u106 106),Z1487,Z1487⟩,⟨Z2359,Z6106,Z2359,Z2359⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7064,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4513 u103 103) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u106 106),(R Z5489 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2609,Z6550,Z2609,Z2609⟩,⟨Z3566,(R Z7199 u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1113 86),Z4705,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1995,Z5692,Z1995,Z1995⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6865,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4239 u87 87),(R Z7679 u111 111),(R u4 Z353 4)⟩,⟨Z1329,(R Z5292 u87 87),Z1329,Z1329⟩,⟨Z2213,Z5803,Z2213,Z2213⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6983,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u14 Z607 14),(R Z4367 u91 91),(R Z7827 u111 111),(R u14 Z607 14)⟩,⟨(R u15 Z1565 15),Z5404,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2418,Z6194,Z2418,Z2418⟩,⟨(R (R Z3263 u111 111) u125 125),Z7098,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4544 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨Z2661,(R Z6678 u111 111),Z2661,Z2661⟩,⟨Z3595,(R (R Z7247 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R (R Z7467 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1135,(R Z5201 u87 87),Z1135,Z1135⟩,⟨Z2047,(R (R Z5714 u103 103) u106 106),Z2047,Z2047⟩,⟨(R u53 Z2821 53),Z6892,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4272 u103 103),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5317 u91 91) u106 106),Z1358,Z1358⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4396,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u14 Z665 14)⟩,⟨(R u96 Z1640 96),(R Z5427 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2477 u64 64),(R (R Z6290 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3418,(R (R Z7144 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z914,(R Z4574 u106 106),Z914,Z914⟩,⟨(R u68 Z1859 68),(R Z5544 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,(R (R Z6730 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3680,Z7274,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z3935 u106 106),(R (R Z7530 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u86 Z1224 86),(R (R Z5225 u87 87) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2081 u103 103),(R Z5743 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2907 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z493,Z4302,(R (R Z7768 u64 64) u128 128),Z493⟩,⟨(R u96 Z1432 96),Z5339,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2285,Z5974,Z2285,Z2285⟩,⟨(R Z3075 u64 64),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4473 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1700 65),(R (R Z5460 u91 91) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z7176,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z976 4),Z4602,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,Z5572,Z1935,Z1935⟩,⟨Z2714,(R (R Z6763 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3722,Z7300,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3730,Z7321,(R u1 Z11 1)⟩,⟨(R u4 Z986 4),Z4609,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1946,Z5578,Z1946,Z1946⟩,⟨(R u53 Z2721 53),Z6775,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4189 u87 87),(R (R Z7566 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z5231 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z5751 u103 103),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2914 57),Z6928,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4312,(R (R Z7781 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1447,Z5359,Z1447,Z1447⟩,⟨(R Z2292 u106 106),Z6010,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3088,Z7043,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z715 15),Z4480,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1729,(R (R Z5467 u91 91) u106 106),Z1729,Z1729⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3536,(R Z7185 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7380 u111 111),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z4678,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,(R Z5667 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z6833,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4216 u87 87) u106 106),(R (R Z7626 u64 64) u128 128),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1310,(R (R Z5265 u87 87) u103 103),Z1310,Z1310⟩,⟨Z2160,(R Z5779 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2937 121),Z6961,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4346 u91 91),(R (R Z7807 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1500,(R Z5381 u106 106),Z1500,Z1500⟩,⟨(R u62 Z2365 62),Z6126,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7073,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z758,(R Z4529 u103 103),Z758,Z758⟩,⟨Z1787,(R Z5495 u91 91),Z1787,Z1787⟩,⟨Z2634,Z6630,Z2634,Z2634⟩,⟨Z3575,Z7217,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R (R Z7443 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1119 86),Z4712,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2030,Z5698,Z2030,Z2030⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6877 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4250 u87 87),Z7688,(R u68 Z371 68)⟩,⟨Z1337,(R Z5298 u87 87),Z1337,Z1337⟩,⟨Z2223,Z5811,Z2223,Z2223⟩,⟨(R u57 Z2956 57),Z6997,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4377 u103 103),Z7835,(R u14 Z654 14)⟩,⟨(R u15 Z1570 15),Z5411,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2455,(R Z6222 u111 111),Z2455,Z2455⟩,⟨Z3339,Z7119,Z3339,Z3339⟩⟩,⟨⟨Z864,(R Z4556 u106 106),Z864,Z864⟩,⟨(R u4 Z1831 4),Z5529,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R (R Z6698 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3637,(R Z7254 u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R Z7476 u111 111),(R u68 Z166 68)⟩,⟨Z1154,(R (R Z5210 u87 87) u91 91),Z1154,Z1154⟩,⟨Z2067,(R Z5721 u103 103),Z2067,Z2067⟩,⟨(R (R Z2857 u87 87) u103 103),Z6902,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z431 65),Z4277,(R Z7745 u111 111),(R u65 Z431 65)⟩,⟨Z1394,(R Z5323 u91 91),Z1394,Z1394⟩,⟨Z2252,Z5857,Z2252,Z2252⟩,⟨(R u121 Z3026 121),Z7018,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z670 14),Z4405,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 Z1653 96),(R Z5445 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2495,Z6326,Z2495,Z2495⟩,⟨Z3428,Z7156,Z3428,Z3428⟩⟩,⟨⟨Z935,(R Z4580 u106 106),Z935,Z935⟩,⟨Z1871,(R Z5550 u106 106),Z1871,Z1871⟩,⟨Z2699,Z6739,Z2699,Z2699⟩,⟨Z3692,(R Z7280 u111 111),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R (R Z7342 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4620,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1950,Z5585,Z1950,Z1950⟩,⟨(R u53 Z2726 53),Z6783,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,(R (R Z4196 u87 87) u91 91),(R (R Z7577 u64 64) u128 128),Z228⟩,⟨(R u57 Z1254 57),(R (R Z5248 u87 87) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5757 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2920 57),Z6935,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4321 u91 91),(R Z7788 u111 111),Z546⟩,⟨(R Z1471 u61 61),(R Z5364 u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u109 Z2330 109),Z6030,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3098,Z7049,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z719 15),Z4494,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1739,(R Z5474 u91 91),Z1739,Z1739⟩,⟨Z2598,Z6486,Z2598,Z2598⟩,⟨Z3542,Z7191,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4690,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1976,Z5674,Z1976,Z1976⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6845 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4226 u87 87),Z7641,(R u4 Z340 4)⟩,⟨Z1315,(R (R Z5271 u87 87) u106 106),Z1315,Z1315⟩,⟨Z2191,(R Z5785 u106 106),Z2191,Z2191⟩,⟨(R u121 Z2944 121),(R Z6968 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4354 u91 91),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 Z586 68)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z5389,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R u109 Z2376 109),Z6150,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7081 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4534 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1799,(R Z5500 u91 91),Z1799,Z1799⟩,⟨Z2645,(R (R Z6650 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3583,(R (R Z7226 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3860,Z7457,(R u4 Z149 4)⟩,⟨(R u86 Z1124 86),Z4720,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2034,Z5704,Z2034,Z2034⟩,⟨(R u53 Z2808 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4257,(R Z7702 u111 111),(R u68 Z378 68)⟩,⟨Z1343,(R Z5303 u87 87),Z1343,Z1343⟩,⟨Z2235,Z5839,Z2235,Z2235⟩,⟨(R (R Z2998 u106 106) u126 126),Z7001,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4384 u106 106),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u14 Z658 14)⟩,⟨(R u96 Z1583 96),(R Z5419 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2463,Z6254,Z2463,Z2463⟩,⟨Z3353,Z7128,Z3353,Z3353⟩⟩,⟨⟨(R u86 Z891 86),(R Z4566 u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1837 4),(R Z5535 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,Z6714,Z2675,Z2675⟩,⟨Z3645,Z7261,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R Z7483 u111 111),(R u68 Z170 68)⟩,⟨Z1192,(R (R Z5215 u87 87) u91 91),Z1192,Z1192⟩,⟨Z2072,(R Z5734 u103 103),Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z6908,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4291,(R (R Z7753 u64 64) u128 128),(R u14 Z459 14)⟩,⟨Z1404,(R Z5329 u103 103),Z1404,Z1404⟩,⟨Z2264,Z5865,Z2264,Z2264⟩,⟨(R u121 Z3037 121),(R Z7024 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4410,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5450 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6342,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3458,(R (R Z7162 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4588 u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1903 117),Z5556,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2704,(R Z6745 u111 111),Z2704,Z2704⟩,⟨Z3710,(R Z7287 u111 111),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7359 u111 111),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4662,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1962,(R Z5657 u103 103),Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R Z6790 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4205 u87 87),(R (R Z7587 u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u121 Z1279 121),(R Z5254 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2141,(R Z5769 u106 106),Z2141,Z2141⟩,⟨(R u57 Z2927 57),Z6940,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4328 u91 91) u103 103),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 Z555 4)⟩,⟨Z1479,(R Z5370 u103 103),Z1479,Z1479⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6090 u111 111),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3102,Z7058,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z723 15),Z4510,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1760 u106 106),(R Z5478 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2606,Z6534,Z2606,Z2606⟩,⟨Z3550,Z7196,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1105 86),Z4696,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1986,Z5679,Z1986,Z1986⟩,⟨(R u53 Z2756 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4234 u87 87),(R (R Z7659 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1326,(R Z5278 u87 87),Z1326,Z1326⟩,⟨Z2207,Z5798,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6980,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4358 u91 91),(R (R Z7822 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5400,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2409,(R (R Z6166 u64 64) u128 128),Z2409,Z2409⟩,⟨(R (R Z3259 u125 125) u128 128),Z7089,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z811,(R Z4540 u103 103),Z811,Z811⟩,⟨Z1815,(R Z5507 u91 91),Z1815,Z1815⟩,⟨Z2658,(R (R Z6670 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3591,Z7239,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,Z7462,(R u4 Z158 4)⟩,⟨(R u86 Z1128 86),(R (R Z5193 u87 87) u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2041,(R (R Z5711 u103 103) u106 106),Z2041,Z2041⟩,⟨(R u53 Z2818 53),Z6886,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4266,(R (R Z7726 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1349,(R Z5311 u87 87),Z1349,Z1349⟩,⟨Z2239,Z5844,Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z7005,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4393,(R (R Z7848 u64 64) u128 128),(R u14 Z662 14)⟩,⟨(R u96 Z1635 96),(R Z5424 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2472,Z6278,Z2472,Z2472⟩,⟨Z3373,(R (R Z7136 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u86 Z901 86),(R Z4570 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),(R Z5539 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,Z6724,Z2680,Z2680⟩,⟨Z3674,Z7265,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3914 u91 91),(R (R Z7500 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5221 u87 87) u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2078 u103 103),(R Z5739 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2901,Z6912,Z2901,Z2901⟩⟩,⟨⟨(R Z490 u106 106),Z4298,(R Z7763 u111 111),(R Z490 u106 106)⟩,⟨(R Z1419 u32 32),Z5335,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,Z5962,Z2275,Z2275⟩,⟨Z3072,(R Z7031 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z707 15),Z4420,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),(R (R Z5455 u91 91) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6370,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4597,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5568,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2709,Z6758,Z2709,Z2709⟩,⟨Z3718,Z7297,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3782,Z7366,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4672,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R Z5662 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z6812,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4211 u87 87) u103 103),(R Z7602 u111 111),(R u15 Z301 15)⟩,⟨Z1299,(R (R Z5261 u87 87) u103 103),Z1299,Z1299⟩,⟨Z2154,(R Z5774 u106 106),Z2154,Z2154⟩,⟨(R u121 Z2932 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4333 u91 91),(R (R Z7802 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R Z1495 u125 125),(R Z5376 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2360 62),Z6110,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7065 u111 111),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4516 u103 103) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1764 u106 106),(R Z5490 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,Z6562,Z2610,Z2610⟩,⟨Z3569,(R (R Z7201 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,Z7428,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1114 86),Z4706,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2000,Z5693,Z2000,Z2000⟩,⟨(R u117 Z2780 117),(R Z6866 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4240 u87 87),(R (R Z7681 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1330,(R Z5293 u87 87),Z1330,Z1330⟩,⟨Z2214,Z5804,Z2214,Z2214⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z6989 u111 111),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4368 u91 91),(R (R Z7829 u64 64) u128 128),(R u109 Z644 109)⟩,⟨Z1566,Z5405,Z1566,Z1566⟩,⟨(R u15 Z2419 15),Z6206,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),(R Z4549 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5525,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6682,Z2663,Z2663⟩,⟨Z3596,Z7248,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,Z7468,(R u68 Z162 68)⟩,⟨Z1137,(R Z5204 u87 87),Z1137,Z1137⟩,⟨Z2052,(R (R Z5716 u103 103) u106 106),Z2052,Z2052⟩,⟨(R u53 Z2822 53),Z6895,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4273 u106 106),(R (R Z7732 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1362,(R Z5318 u91 91),Z1362,Z1362⟩,⟨Z2243,Z5851,Z2243,Z2243⟩,⟨(R u57 Z3012 57),Z7009,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4397,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1643 96),(R Z5428 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2478 u64 64),Z6306,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3420,Z7145,Z3420,Z3420⟩⟩,⟨⟨Z917,(R Z4576 u106 106),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z5545 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2695,Z6732,Z2695,Z2695⟩,⟨Z3682,(R Z7275 u111 111),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3938,(R (R Z7538 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),(R Z5226 u87 87),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2082,(R Z5744 u103 103),Z2082,Z2082⟩,⟨Z2908,Z6917,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z499 15),Z4303,(R (R Z7775 u64 64) u128 128),(R u15 Z499 15)⟩,⟨(R u96 Z1433 96),(R Z5352 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2287,Z5978,Z2287,Z2287⟩,⟨Z3076,(R (R Z7036 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z711 15),(R Z4474 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1706,(R (R Z5461 u91 91) u103 103),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6402,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,Z7180,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2715,Z6764,Z2715,Z2715⟩,⟨Z3724,Z7301,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34647 ok34647)
