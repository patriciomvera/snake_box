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
private def s32834 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 3825541159) (lf 8486421103894734667822) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 7231844335302459260950) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 95666572001326) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9371954894725486215220) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1022421580158320678) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587504) (lf 96767761055776) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546404981246148614) (lf 918836583665713159) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 1035930175722389562) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 693631314737446924) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496542763149099064) (lf 120958627840056) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375612443) (lf 1144031961552699399) (lf 6375612443) (lf 6375612443)) (node (lf 4228341815) (lf 1117018059967332436) (lf 4228341815) (lf 4228341815)) (node (lf 1013430876934635680) (lf 846754801579950094) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 8486511175887282241582) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1022408384944848918) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 7010591492808599076886) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 98959670804485) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 1035930175722176566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 15235219512) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 972865486751203360) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 1116994971095728186) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 8855464078357723643962) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 103363488743436) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208914994659388) (lf 8117540274411494113342) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6375858191) (lf 1144039658604183652) (lf 6375858191) (lf 6375858191)) (node (lf 12819341473) (lf 9371972927815693402198) (lf 12819341473) (lf 12819341473)) (node (lf 9003074085041039229092) (lf 6789077440436839301140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 963869282075590708) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 1022418280818081818) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 972859989193064470) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 1116991671687872519) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1008923970718318646) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 124807858077766) (lf 51132995510293) (lf 51132995510293)) (node (lf 958517) (lf 6936804525309719674918) (lf 958517) (lf 958517))) (node (node (lf 3959644179) (lf 1117004865827602437) (lf 3959644179) (lf 3959644179)) (node (lf 16711622809) (lf 8265105227498765598796) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 7010429358823966933006) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 114362497499206) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 1144050653250650117) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 9372063005305799114848) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 7010501419716539875348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 1062952877562298508) (lf 8855355988668131672116) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16040730767) (lf 124805307940896) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 7969849208440028119066) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 125353251864630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 1117019159478976566) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 6493893502061884063756) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 107763951239216) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911061) (lf 136348368306260) (lf 4093911061) (lf 4093911061)) (node (lf 855787295844221098) (lf 9150666036628746534988) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555800657) (lf 693632414249074702) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162391) (lf 15570108510) (lf 3162391) (lf 3162391))) (node (node (lf 56628540153895) (lf 1035923578652377134) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878448541828) (lf 1022408384273760268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 108861583835156) (lf 66527500738633) (lf 66527500738633)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1008901980485746734) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022418280415428628) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 87970996813846) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 765696608578928779) (lf 1026916381612605486) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 105015105904783) (lf 9371972909123995729972) (lf 105015105904783) (lf 105015105904783)) (node (lf 16175079633) (lf 1022418282294476848) (lf 16175079633) (lf 16175079633)) (node (lf 1085497268139327664) (lf 8117414157129253093408) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117657945956486) (lf 963872583899070522) (lf 117657945956486) (lf 117657945956486)) (node (lf 9002857884217955877012) (lf 8265105217603160948794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 7010483400919983849484) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238745) (lf 104466221613116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4228128783) (lf 1080987064797626464) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1144040757645852756) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 855762000834707470) (lf 1876195) (lf 1876195)) (lf 3309863))) (node (node (node (lf 172037) (lf 3457393) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 8486529190285791756334) (lf 3959808043) (lf 3959808043)) (node (lf 1486229663507824650) (lf 1022425977131155478) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1859755) (lf 846759199626461206) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 837768490630152199) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 112155823800374) (lf 11879702673) (lf 11879702673)) (node (lf 12470386349580669698066) (lf 1022435875286089788) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2023603) (lf 10738188320) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 1144016568389681159) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 9150620990736868098106) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454455960) (lf 107761535320076) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2089087) (lf 12751454270) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844475918) (lf 1117019159478976517) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12685090993) (lf 9150666042126304673878) (lf 12685090993) (lf 12685090993)) (node (lf 1892455) (lf 675621314274443284) (lf 1892455) (lf 1892455)) (lf 3473719))) (node (node (node (lf 204805) (lf 3375485) (lf 204805) (lf 204805)) (node (lf 12685025445) (lf 1144013269854765108) (lf 12685025445) (lf 12685025445)) (node (lf 130306960662733) (lf 1044959918455324698) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 10067099670) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 1144013269854748679) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1117010363385823286) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 15235416144) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114405) (lf 7010609516003201613862) (lf 16712114405) (lf 16712114405))) (node (node (lf 102264984453258) (lf 1144026464598868044) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584834534455804051498) (lf 9150548943038434689100) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305037) (lf 6124994650483552600078) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 6862999539014284247086) (lf 1351717) (lf 1351717)) (node (lf 1017928977795809475) (lf 9372026978707803340900) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1908841) (lf 7969822183543728963604) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 1384581) (lf 112159246352389) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 1008905279020630068) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855843971214) (lf 1022413883442593828) (lf 130855843971214) (lf 130855843971214)) (node (lf 1974385) (lf 107762474844186) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 131950321729590) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 1144050653250650166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 5903624713299868942348) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 972874282844225584) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241624097) (lf 139647037456468) (lf 6241624097) (lf 6241624097)) (node (lf 855786745484361882) (lf 1026938369496236116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 7010483402019495477262) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293463)) (node (node (lf 88858040197222780681601030) (lf 7527109347266800336942) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687883331) (lf 1022431474018287628) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 990873288190951444) (lf 128108608659657) (lf 128108608659657)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1116988373153251374) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022431474555158548) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 7010510428015306260502) (lf 893003) (lf 893003))) (node (node (lf 13758472331) (lf 1080959575597105157) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 9150666023434607001652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 1022431476434206768) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 104464342564896) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 1008908580172857402) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 9150548933142830039098) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509769) (lf 87970325725196) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933528) (lf 118759872987196) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4228079639) (lf 1144037459580928096) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 8412724221582542372950) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069)) (lf 3522863))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 1433771) (lf 8855473078959908634670) (lf 1433771) (lf 1433771)) (node (lf 42336231399437) (lf 82470016630806) (lf 42336231399437) (lf 42336231399437)) (node (lf 925805) (lf 855766398881218582) (lf 925805) (lf 925805))) (node (node (lf 3288604689) (lf 98964972666932) (lf 3288604689) (lf 3288604689)) (node (lf 11879702673) (lf 1144026463994478646) (lf 11879702673) (lf 11879702673)) (node (lf 1728707) (lf 1044959920871243838) (lf 1728707) (lf 1728707)) (node (lf 1108019663920054450) (lf 103365099356196) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416458905) (lf 963882479503720524) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 9372062984415078187066) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1802394) (lf 118756651761676) (lf 1802394) (lf 1802394)) (node (lf 1720444884026638398) (lf 8560226106682844512324) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15100813465) (lf 1144040758115811430) (lf 15100813465) (lf 15100813465)) (node (lf 855787295642878112) (lf 8855464099248444571744) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 108203214755541699262988326) (lf 6789122476433113088020) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277113))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 15906250893) (lf 8264979113515059462196) (lf 15906250893) (lf 15906250893)) (node (lf 1062970472298815684) (lf 1022418281220735008) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449927727) (lf 87971265249306) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 112155286749189) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1080987063388209206) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 15235481688) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 114360350015526) (lf 2023543) (lf 2023543))) (node (node (lf 6241394715) (lf 123154362794068) (lf 6241394715) (lf 6241394715)) (node (lf 11584834533905444192282) (lf 9371954907919625748556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8523620447) (lf 7305586271203111387150) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 13959413840) (lf 3211529) (lf 3211529))) (node (node (lf 12148056227) (lf 9150395804158429397038) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 9372063008604333998182) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 8117414150532183326740) (lf 66528037642343) (lf 66528037642343)) (lf 3260743))) (node (node (node (lf 1646737) (lf 810743599364210734) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 8265105214304626065460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1022424878559035428) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 972862188216320026) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 136348368306230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 8412634134196832010298) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 7674512144379207122956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 127555160834096) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241624077) (lf 1026938369496236037) (lf 6241624077) (lf 6241624077)) (node (lf 499771) (lf 1144031961552699476) (lf 499771) (lf 499771)) (node (lf 123709890961569) (lf 87970459942926) (lf 123709890961569) (lf 123709890961569)) (lf 3490077)) (node (node (lf 783718705347707014) (lf 8412553062806469427246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118210990497987) (lf 15234859020) (lf 118210990497987) (lf 118210990497987)) (node (lf 136904835915977) (lf 5903651740395191353366) (lf 136904835915977) (lf 136904835915977)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 8855401021365870575662) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 15234924564) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 7010555464011580047382) (lf 909355) (lf 909355))) (node (node (lf 3154255887) (lf 1116988374025961518) (lf 3154255887) (lf 3154255887)) (node (lf 1450033) (lf 102260219002934) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 1022420481854636088) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 8560181050895361425440) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 1035930177937129530) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 8855446063959214129210) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 101164465455116) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 127555966140476) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375858203) (lf 1080989263820882020) (lf 6375858203) (lf 6375858203)) (node (lf 140200551866543) (lf 9371954913417183887446) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 120955809267726) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 9372026949020989390894) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 1022405086678351898) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893005) (lf 8117459187627968741398) (lf 893005) (lf 893005))) (node (node (lf 10805715087) (lf 1035926879268028468) (lf 10805715087) (lf 10805715087)) (node (lf 1450129) (lf 126450682986550) (lf 1450129) (lf 1450129)) (node (lf 51133264076869) (lf 15235317828) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131093) (lf 11006623780) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1035940071327039564) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 127552744914956) (lf 6510321749) (lf 6510321749)) (node (lf 17114775742) (lf 990899676470018116) (lf 17114775742) (lf 17114775742))) (node (node (lf 2617548835) (lf 1144046255204073477) (lf 2617548835) (lf 2617548835)) (node (lf 104465954111648) (lf 9150621011627589025888) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805324288199) (lf 7969714097152671875092) (lf 135805324288199) (lf 135805324288199)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498378748044) (lf 9371783757939645825076) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1062970472097415308) (lf 1022425977802244128) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974511) (lf 828747000140202010) (lf 1974511) (lf 1974511))) (node (node (lf 12013723795) (lf 117653515976709) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1080989262411497526) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 15570108515) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 8560118009296671146032) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093861901) (lf 126452763508820) (lf 4093861901) (lf 4093861901)) (node (lf 103916399583387) (lf 9371972922318135263308) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051105) (lf 5903651735997144842254) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 14496284760) (lf 3326217) (lf 3326217))) (node (node (lf 15369412773) (lf 95663149203502) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 1022399588180606988) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 855765299369590804) (lf 66527500754985) (lf 66527500754985)) (lf 3457357))) (node (node (node (lf 7379454317793767374980) (lf 918829986595848197) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 8412724202890844700724) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192721) (lf 15235055652) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 10335535130) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691192343) (lf 139646432886791) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025317) (lf 9371864826031473524794) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 5903633720499123699724) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 855785090578890808) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998019837231116) (lf 1080981567239487574) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12685107381) (lf 1117015860944044116) (lf 12685107381) (lf 12685107381)) (node (lf 1013430876934635680) (lf 96766553096206) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440927)) (node (node (lf 1035923583015338118) (lf 9371783754641110941742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1022431474152505358) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 84672461881366) (lf 136904835899593) (lf 136904835899593)) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 8855355985369596788782) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022405086275698708) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 7305631311597431685142) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403045515) (lf 963865983540641799) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 8486529193584326639668) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206733) (lf 1022431475763118118) (lf 15101206733) (lf 15101206733)) (node (lf 8892402629997261095088) (lf 7969822190140798730272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118207768879251) (lf 918836587625283642) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 1080966172667183162) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 84671790792716) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 12348801080) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214780943) (lf 1144031962157006934) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 1144039658134208596) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 103363622961166) (lf 1859683) (lf 1859683)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 8855446057362144362542) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 1022413882503069718) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 7674674279463350894614) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 98964972421172) (lf 1140973581) (lf 1140973581)) (node (lf 1369155862660448272) (lf 1080966172666970166) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5704933443) (lf 1022421581634715708) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 118757993938976) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1116994970222804999) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 9150611983537613340730) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570648) (lf 855760901323079692) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 208914457788476) (lf 118760007204926) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10551816850932691550222) (lf 1144039658738401380) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12819308721) (lf 8855473100950141190230) (lf 12819308721) (lf 12819308721)) (node (lf 8707908163813707907236) (lf 6936651393026784149524) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359031))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 11879669925) (lf 1008905279020384308) (lf 11879669925) (lf 11879669925)) (node (lf 121510062301381) (lf 1022420479841370138) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941733) (lf 118757322850326) (lf 1941733) (lf 1941733))) (node (node (lf 14026940557) (lf 1116991672695062580) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1026938369496236086) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1022435876628267088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 7674674288259443916838) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959644171) (lf 1144026463994478597) (lf 3959644171) (lf 3959644171)) (node (lf 1116994424494424216) (lf 8412679180088710447180) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6241820749) (lf 666610816484802574) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 8117540278809540624454) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 1144050653720461432) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8855473108646722584676) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 90169885884436) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 1062952877964951692) (lf 9150503893848021368884) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16040648847) (lf 1044959918857977888) (lf 16040648847) (lf 16040648847)) (node (lf 2089199) (lf 8117423161029972967450) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 126450682740741) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 1144040757645852726) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 7010402336126691033100) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 108863462883376) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241394709) (lf 139646433132549) (lf 6241394709) (lf 6241394709)) (node (lf 855787295844221082) (lf 9372026965513663807564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555800609) (lf 84671925010446) (lf 53332555800609) (lf 53332555800609)) (lf 3211543)) (node (node (lf 56628003266595) (lf 1080959575597170734) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026932878649892996) (lf 1022418279878557708) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738601) (lf 114359142055956) (lf 66527500738601) (lf 66527500738601)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1026916379263664174) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022420479438716948) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 90170020102166) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155085) (lf 1035923578652311557) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 8855473082258443518004) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 1022420481317765168) (lf 15101206673) (lf 15101206673)) (node (lf 974965) (lf 846764697184600096) (lf 974965) (lf 974965))) (node (node (lf 117657878806662) (lf 1008908577555300357) (lf 117657878806662) (lf 117657878806662)) (node (lf 9002857885867424645268) (lf 8412679170193105797178) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048106303450790821912) (lf 7674566187574735667212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238713) (lf 107764756545596) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375612431) (lf 1080987064931844192) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1117024657037197396) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 104463134605326) (lf 1892579) (lf 1892579)) (lf 3162411))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 3154468875) (lf 8855464071760653877294) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 1022431474689376278) (lf 1679437) (lf 1679437)) (node (lf 130857723248810) (lf 103364159832086) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 2214731789) (lf 918833285130780677) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 963882476215304246) (lf 16174686383) (lf 16174686383)) (node (lf 1761491) (lf 1044959920737026108) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 127554087092256) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 112155823800325) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119897) (lf 9371981919621785370682) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832787611) (lf 8117459182130410602508) (lf 14832787611) (lf 14832787611)) (node (lf 1720444884563640414) (lf 127556100358206) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1318945) (lf 1117019160351539302) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 9372026971011221946454) (lf 12685090977) (lf 12685090977)) (node (lf 57731273252903) (lf 82473304375316) (lf 57731273252903) (lf 57731273252903)) (lf 3522871))) (node (node (node (lf 335877) (lf 3391869) (lf 335877) (lf 335877)) (node (lf 11879620749) (lf 7527109350565335220276) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301325) (lf 1022407286104293408) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 127553416003606) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 102258474139653) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 1144031961552699446) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726246480931749908) (lf 1022438076188426328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712114357) (lf 103365233573926) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214813717) (lf 117653516222469) (lf 2214813717) (lf 2214813717)) (node (lf 11584834534455804051482) (lf 9371909871923351961676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15034196172) (lf 6936651389728249266190) (lf 15034196172) (lf 15034196172)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 810743596075876398) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9372063007504822370404) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 828743701605318676) (lf 62129454243941) (lf 62129454243941)) (lf 3162439))) (node (node (node (lf 1646725) (lf 9060384773) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 1080962874132299828) (lf 26941189316623) (lf 26941189316623)) (node (lf 15973613710) (lf 1022418281489170468) (lf 15973613710) (lf 15973613710)) (node (lf 62129856716849) (lf 108861986488346) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 131948911968263) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568007182266614972436) (lf 918836584202731578) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004270019068102) (lf 6936642381429482881036) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130775) (lf 118759067680816) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093812749) (lf 1008923970718318597) (lf 4093812749) (lf 4093812749)) (node (lf 1548349) (lf 1035945568885194836) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 7231844330904412749838) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326231)) (node (node (lf 88859811120682653817520134) (lf 837765193840148526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 1022438071088152588) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803303) (lf 120956211920916) (lf 136905372803303) (lf 136905372803303)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1144009971320127534) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022438071625023508) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 7674593214670058078230) (lf 892971) (lf 892971))) (node (node (lf 13758505101) (lf 1080959577006932014) (lf 13758505101) (lf 13758505101)) (node (lf 8781442908838841073806) (lf 9372026952319524274228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 1022435874480783408) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 7305793446681575456800) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 1026922976333217797) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 9371909862027747311674) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 8117306059743079727116) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 990895278423507004) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375563287) (lf 1144037459715145824) (lf 6375563287) (lf 6375563287)) (node (lf 12819325103) (lf 8486511197877514797142) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 972855591146553358) (lf 57731139018789) (lf 57731139018789)) (lf 3178801))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 9150620984139798331438) (lf 1400995) (lf 1400995)) (node (lf 51132727140421) (lf 124804636852246) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 8560145016600784257046) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 1026919677798285317) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 117653516222518) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 15235268670) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 104464611000356) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 1008918475777507404) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 963882476215369804) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14765670554) (lf 8560280119092047478796) (lf 14765670554) (lf 14765670554)) (node (lf 14093884494345342271550) (lf 114362363281476) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 104466222612656) (lf 9150612004428334268512) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563297027211302) (lf 6936696429023057936404) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309881))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 12684927117) (lf 8486340042399976734772) (lf 12684927117) (lf 12684927117)) (node (lf 990906280989720716) (lf 1022420480244023328) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523735087) (lf 91269800181786) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 112159112134710) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1117015860944044086) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 14764761180) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 118758396592166) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111373) (lf 125351037140997) (lf 1812111373) (lf 1812111373)) (node (lf 105016045559979) (lf 8486529206778466173004) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523604055) (lf 7969669057857863204878) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 15369281699) (lf 9371756733043346669614) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 9372063014101892137072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 846758100114833428) (lf 62129454243913) (lf 62129454243913)) (lf 3293511))) (node (node (node (lf 1384601) (lf 95666437537838) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 8855401024664405458996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 1022425978070679588) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 118757591285786) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966046916740) (lf 136347495350279) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 8486421110491804434490) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270018969750) (lf 8117234002149041668108) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050661371723990) (lf 7010609525898806263864) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164982626674442252) (lf 1035945568885194757) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 499765) (lf 1026943867054456916) (lf 499765) (lf 499765)) (node (lf 123709890896033) (lf 7010510423617259749390) (lf 123709890896033) (lf 123709890896033)) (lf 3522845)) (node (node (lf 8486285992611741450374) (lf 8486340039101441851438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 1022405085873045518) (lf 14430052551) (lf 14430052551)) (node (lf 136904835915945) (lf 7010456384819777716246) (lf 136904835915945) (lf 136904835915945)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 9150548926545760272430) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1022401787874983958) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 8560081966206000955414) (lf 811051) (lf 811051))) (node (node (lf 11745239183) (lf 1144009971319816197) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 963872580610506806) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 1022421581366280248) (lf 132506252353681) (lf 132506252353681)) (node (lf 13651122103079349665842) (lf 108862389141536) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972893717) (lf 1080966172666970117) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 9150593969139103825978) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930377) (lf 7010609501709550452748) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121530463204868280) (lf 107764890763326) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228046863) (lf 1117018059967332357) (lf 4228046863) (lf 4228046863)) (node (lf 139650796044462) (lf 8486529212276024311894) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132933) (lf 9530228750) (lf 130307766132933) (lf 130307766132933)) (lf 3375413))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 9372062977818008420398) (lf 12550791339) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 1022407285701640218) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175177957) (lf 108861718052886) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 1080962875541815348) (lf 11879456911) (lf 11879456911)) (node (lf 1974449) (lf 131948912214070) (lf 1974449) (lf 1974449)) (node (lf 51133264076821) (lf 1022431477910601798) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131061) (lf 6789194543922755797030) (lf 8121131061) (lf 8121131061))) (node (node (lf 221203) (lf 1035940071326973957) (lf 221203) (lf 221203)) (node (lf 136901614280873) (lf 1080976068271833164) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321749) (lf 5534689832924518449166) (lf 6510321749) (lf 6510321749)) (node (lf 17114710206) (lf 120959433146436) (lf 17114710206) (lf 17114710206))) (node (node (lf 2885984291) (lf 1144046255673950320) (lf 2885984291) (lf 2885984291)) (node (lf 103366442483872) (lf 9371981940512506298464) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805324288167) (lf 8117288049742616723476) (lf 135805324288167) (lf 135805324288167)) (lf 3473723))) (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1062952877965000868) (lf 918833285667848244) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898083468) (lf 1022435873407041568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 101165404979226) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 117656670355510) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 1117018059967332406) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 15571116136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 101166881374256) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241345549) (lf 131948912214021) (lf 6241345549) (lf 6241345549)) (node (lf 105015911276715) (lf 8855473095452583051340) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 7010456380421731205134) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 127557845188696) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 963865983540707374) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 1022401787203895308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 104463537258516) (lf 66528037642341) (lf 66528037642341)) (lf 3490125))) (node (node (node (lf 2885787659) (lf 918829990421299246) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155307) (lf 8486511179185817124916) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632368042000) (lf 1022413883576811558) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057660081) (lf 127553684439066) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 139647037456438) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025301) (lf 963872580610719802) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 7010438364923710062604) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164280) (lf 104465953177656) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214813719) (lf 1080981567373705302) (lf 2214813719) (lf 2214813719)) (node (lf 1548469) (lf 1144037459110920276) (lf 1548469) (lf 1548469)) (node (lf 123709823844512) (lf 7010591488410552565774) (lf 123709823844512) (lf 123709823844512)) (lf 3490079)) (node (node (lf 1384489) (lf 918829987132964910) (lf 1384489) (lf 1384489)) (node (lf 15503909063) (lf 1022435872199081998) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 6789122477532624715798) (lf 136904835899561) (lf 136904835899561)) (lf 3293529))))) (node (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 9371864819434403758126) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 7969714098252183502870) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476787339) (lf 963865986829303854) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 8855464075059188760628) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948557) (lf 1022435873809694758) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919390896) (lf 101165807632416) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83573018345606) (lf 102263507550266) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002857885867424759956) (lf 1116994970223018042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 6493974566855176880140) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 127555697705016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228128791) (lf 1026943869269082208) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 1080990361923141716) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 7969849201842958352398) (lf 827491) (lf 827491)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 9150593962542034059310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 1022418280549646358) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 101165136543766) (lf 1958115) (lf 1958115))) (node (node (lf 2214731791) (lf 837768490630152197) (lf 2214731791) (lf 2214731791)) (node (lf 11879702697) (lf 1116994970222805046) (lf 11879702697) (lf 11879702697)) (node (lf 5704933395) (lf 1022425979681292348) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 990879885260718112) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1144016568389681157) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 9371972912422530613306) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117012018962432152) (lf 104463000387596) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1711431637323710524) (lf 990896377935134782) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10551960966120767406094) (lf 1080990361923141637) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12819308705) (lf 9150621006130030886998) (lf 12819308705) (lf 12819308705)) (node (lf 9003056068993060733092) (lf 7010438369321756573716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 1080962874132054068) (lf 11879669901) (lf 11879669901)) (node (lf 130306155323589) (lf 1022421579353014298) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 990874387702579222) (lf 1941709) (lf 1941709))) (node (node (lf 11879587985) (lf 1144013269854748677) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 1035945568885194806) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 124808529166416) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564533) (lf 8560118003799113007142) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 1144026464464650316) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8486466156383682871372) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 81373390077966) (lf 761941) (lf 761941)) (node (lf 3326211) (lf 120959567364166) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 1144050653250650119) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9371981942711529554020) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 96766955749396) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178821))) (node (node (node (lf 1187973) (lf 95666571689989) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 9371864822732938641460) (lf 1433647) (lf 1433647)) (node (lf 15973613766) (lf 15235022880) (lf 15973613766) (lf 15973613766)) (node (lf 17114718383) (lf 855768597904474138) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704458261) (lf 126452763508790) (lf 5704458261) (lf 5704458261)) (node (lf 31339638464533) (lf 1117024657037197366) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 639588119208902668) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 936845485825196080) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911053) (lf 139646903238740) (lf 4093911053) (lf 4093911053)) (node (lf 855787295844155546) (lf 9372062994310682837068) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 6493974567954688507918) (lf 53332287299617) (lf 53332287299617)) (lf 3227927)) (node (node (lf 56628540137507) (lf 1116988373153005614) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 1022420478901846028) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 972858889681436692) (lf 132506789404901) (lf 132506789404901)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1035923578652622894) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1022421578950361108) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 6494001593950499291158) (lf 909421) (lf 909421))) (node (node (lf 5167489035) (lf 1035923580733145134) (lf 5167489035) (lf 5167489035)) (node (lf 131404458745999) (lf 9150620987438333214772) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948497) (lf 1022424879364341808) (lf 16174948497) (lf 16174948497)) (node (lf 958547) (lf 103364830920736) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 1008908580038639674) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 8486466146488078221370) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584074776) (lf 8117288045344570212364) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 108864268189756) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6375858209) (lf 1117015861816655968) (lf 6375858209) (lf 6375858209)) (node (lf 69823216672815) (lf 1144046255204073556) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 107761669537806) (lf 1859779) (lf 1859779)) (lf 3244331))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 9150611976940543574062) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921925) (lf 1022435872735952918) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7674701301061115166742) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 918833288956182580) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 1026932871938015286) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 15235252284) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7010591500505180471332) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 112159112200268) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9150666026733141884986) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1802450) (lf 108861046964236) (lf 1802450) (lf 1802450)) (node (lf 1720444884563640382) (lf 108864805060676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 794657) (lf 1117019159478976519) (lf 794657) (lf 794657)) (node (lf 12685025441) (lf 9372062999808240975958) (lf 12685025441) (lf 12685025441)) (node (lf 108203214782563847118798918) (lf 693635712783958036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211577))) (node (node (node (lf 598021) (lf 3416479) (lf 598021) (lf 598021)) (node (lf 15906250917) (lf 837768492375031860) (lf 15906250917) (lf 15906250917)) (node (lf 121509793800333) (lf 1022408385615937568) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 7010483408616565243930) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 102263507337270) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1026943867054456886) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400518164) (lf 124809066037336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547829) (lf 7674701309857208188966) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813709) (lf 117656804573268) (lf 2214813709) (lf 2214813709)) (node (lf 11584834534455803985946) (lf 8412724216084984234060) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 69825498701911) (lf 7010438366023221690382) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 118761215164496) (lf 3383707) (lf 3383707))) (node (node (lf 10773132748219717271556) (lf 8264952088618760306734) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55530505183301) (lf 9150666050922397696102) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 101165002326036) (lf 66527500755045) (lf 66527500755045)) (lf 3211591))) (node (node (node (lf 1253521) (lf 131950455947269) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 1116991671688134708) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855843971214) (lf 1022420480512458788) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129454063665) (lf 936833391197290522) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 131950455947318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 7896125300132025040954) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 7010429357724455305228) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783975) (lf 120958090969136) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241296397) (lf 1008923970718318599) (lf 6241296397) (lf 6241296397)) (node (lf 4094124085) (lf 1080981565829988436) (lf 4094124085) (lf 4094124085)) (node (lf 12986944727638820388896) (lf 7969714093854136991758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375389)) (node (node (lf 96218610196643) (lf 7896044228741662457902) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821732469624815622) (lf 124803965763596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 9932881940) (lf 132506789404873) (lf 132506789404873)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8265105211006091182126) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1044959918052671508) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 8560036930209727168534) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 1080959575597105159) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 9372062981116543303732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1022438073504071728) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 8560172043696106668064) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 1026922978548154426) (lf 5972893719) (lf 5972893719)) (node (lf 34638307680295) (lf 8412724206189379584058) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509721) (lf 8117315066942334484492) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521802424) (lf 120958896275516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228079631) (lf 1035953265466703877) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 8855446079352376918102) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 118756785979406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244337))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 9371981913024715604014) (lf 1532075) (lf 1532075)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 893029) (lf 104463671476246) (lf 893029) (lf 893029))) (node (node (lf 5436219409) (lf 1026919680013271092) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 123151745450038) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972369477) (lf 1022431477776384068) (lf 48933972369477) (lf 48933972369477)) (node (lf 991349) (lf 118758262374436) (lf 991349) (lf 991349))) (node (node (lf 14564139161) (lf 1026932871938015237) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 1008918473160163404) (lf 12416622761) (lf 12416622761)) (node (lf 1720474) (lf 120955675049996) (lf 1720474) (lf 1720474)) (node (lf 17114775790) (lf 8560262135479863541828) (lf 17114775790) (lf 17114775790))) (node (node (lf 123156108083344) (lf 1117024657909678192) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612640) (lf 9371972933313251541088) (lf 104466222612640) (lf 104466222612640)) (node (lf 131407277777095) (lf 7010483405318030360596) (lf 131407277777095) (lf 131407277777095)) (lf 3359035))) (node (node (node (lf 598041) (lf 3539325) (lf 598041) (lf 598041)) (node (lf 15906152589) (lf 8855274923874838855732) (lf 15906152589) (lf 15906152589)) (node (lf 1062963875027648652) (lf 1022421579755667488) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194343) (lf 792718203121172506) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 5637586949) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1144037459110920246) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 15235514460) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 11140841510) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093861909) (lf 125353251864660) (lf 4093861909) (lf 4093861909)) (node (lf 105016045559963) (lf 8855464088253328293964) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 675618015739559950) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 990910671586295896) (lf 3260681) (lf 3260681))) (node (node (lf 12148088997) (lf 837765192095285294) (lf 12148088997) (lf 12148088997)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 103364025614356) (lf 62129454243881) (lf 62129454243881)) (lf 3342663))) (node (node (node (lf 1646745) (lf 837765197128482862) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 9150548929844295155764) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 1022431475628900388) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 990876586725834778) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 98966248267908) (lf 139646432886789) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916265447573) (lf 8855355991966666555450) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 666609716973174796) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 103366441533496) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239933460) (lf 1035945571099918422) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12685107381) (lf 1035951066443415636) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 747675609777618958) (lf 123709622460577) (lf 123709622460577)) (lf 3359007)) (node (node (lf 1035920284480454790) (lf 8855274920576303972398) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430036163) (lf 1022413881966198798) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803301) (lf 7969687076654419230742) (lf 136905372803301) (lf 136905372803301)) (lf 3178841)))) (node (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 9371909855430677545006) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1022405086409916438) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164704931299370) (lf 96767089967126) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11745222795) (lf 1144009971790233646) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 1008908577555300406) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609772716176) (lf 1022431476971077688) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 936836689732173856) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 1080966174076698682) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 9371954898024021098554) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930329) (lf 8117414146134136815628) (lf 136904298930329) (lf 136904298930329)) (node (lf 208914994790492) (lf 108864402407486) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6375530511) (lf 1117018060839911524) (lf 6375530511) (lf 6375530511)) (node (lf 12819341497) (lf 8855464093750886432854) (lf 12819341497) (lf 12819341497)) (node (lf 128108474179749) (lf 127552879132686) (lf 128108474179749) (lf 128108474179749)) (lf 3424565))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 837768490630168628) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1022408385213284378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 114359276273686) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 1116991671687872517) (lf 14026940559) (lf 14026940559)) (node (lf 16174686353) (lf 136347495596086) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610181) (lf 1022435875957178438) (lf 64327403610181) (lf 64327403610181)) (node (lf 958565) (lf 8560081975002093977638) (lf 958565) (lf 958565))) (node (node (lf 221195) (lf 1080976068271767557) (lf 221195) (lf 221195)) (node (lf 136901614280857) (lf 1117004865827668044) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510321741) (lf 5903624714399380570126) (lf 6510321741) (lf 6510321741)) (node (lf 140204243271870) (lf 13154107460) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3422855203) (lf 1144046255204073479) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 9150666047623862812768) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 720657310548230164) (lf 128108608413863) (lf 128108608413863)) (lf 3506491))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 1062946280492531852) (lf 7896125296833490157620) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16040730823) (lf 1022438072430329888) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 846761398649716762) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 123154228576310) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 1144039658134208566) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151126) (lf 5460875833932270125068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 103365904662576) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241624091) (lf 131950321729620) (lf 6241624091) (lf 6241624091)) (node (lf 105015911276699) (lf 9150621000632472748108) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 7969687072256372719630) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 14764720220) (lf 3227925) (lf 3227925))) (node (node (lf 1368103) (lf 1008901980485500974) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1022405085738827788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 882786897133862932) (lf 62129454227529) (lf 62129454227529)) (lf 3244369))) (node (node (node (lf 9597722763) (lf 95663149137925) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 8855446060660679245876) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 1022418281623388198) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506789224625) (lf 91270202834976) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838659603) (lf 918836583665713157) (lf 5838659603) (lf 5838659603)) (node (lf 103915996881045) (lf 1008908577555513402) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 675616916227932172) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 114361557975096) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214813711) (lf 1117010363385823237) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 1035953265466703956) (lf 1564735) (lf 1564735)) (node (lf 123709823778976) (lf 101164599672846) (lf 123709823778976) (lf 123709823778976)) (lf 3522847)) (node (node (lf 2751782949) (lf 7896125293534955274286) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 15234875406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 6936696430122569564182) (lf 136905372803273) (lf 136905372803273)) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 963865983540953134) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022413882368851988) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 720658410059857942) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476885643) (lf 1026916381478387758) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 9150611980239078457396) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206729) (lf 15235072038) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367650955440) (lf 7010609512704666730528) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963853893275631750) (lf 102263641767994) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 1144016568389894202) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 6936696424625011425292) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 855787289602146364) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375612439) (lf 1026943869403299936) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705583) (lf 1117019159478976596) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 8117423154432903200782) (lf 843875) (lf 843875)) (lf 3162407))) (node (node (node (lf 106501) (lf 3441009) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 9371954891426951331886) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1022420479572934678) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 7010609507207108591638) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 837768495663366196) (lf 3288473615) (lf 3288473615)) (node (lf 1450159) (lf 1144016568389681206) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 1022431477239513148) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 120957017227296) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 1144016568860000314) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 8855473085556978401338) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150593986187843141784) (lf 8117450174931155845132) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711431637323710524) (lf 120959030493246) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10551960982613844508694) (lf 1080990363332509798) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12819243169) (lf 9371981935014948159574) (lf 12819243169) (lf 12819243169)) (node (lf 9003074083391570215076) (lf 8117243013746342936596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567))) (node (node (node (lf 139269) (lf 3219847) (lf 139269) (lf 139269)) (node (lf 12684976269) (lf 1116991671687888948) (lf 12684976269) (lf 12684976269)) (node (lf 114912724033677) (lf 1022431474957811738) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 120956346138646) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1080981565829988406) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632852) (lf 1044959922079203408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 101166210285606) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 1144026463994478599) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 8855401037858544992332) (lf 34638710399003) (lf 34638710399003)) (node (lf 761933) (lf 5903633721598635327502) (lf 761933) (lf 761933)) (node (lf 3416479) (lf 13288325190) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 810743594062610478) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9150666049822886068324) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 7010591491709087449108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205))) (node (node (node (lf 1253509) (lf 9060139013) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 963869282075836468) (lf 26941189349415) (lf 26941189349415)) (node (lf 13960265870) (lf 1022408385884373028) (lf 13960265870) (lf 13960265870)) (node (lf 1958063) (lf 104463939911706) (lf 1958063) (lf 1958063))) (node (node (lf 5704687637) (lf 131948911968261) (lf 5704687637) (lf 5704687637)) (node (lf 33538661720085) (lf 1144046255204073526) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 78074720927756) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 114361021104176) (lf 17114800375) (lf 17114800375))) (node (node (lf 6241394701) (lf 139646433132551) (lf 6241394701) (lf 6241394701)) (node (lf 846779546229620890) (lf 1008923970718318676) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517712) (lf 6936696425724523053070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277079)) (node (node (lf 56628540203047) (lf 1144009971319881774) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1022425976460066828) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 118757188632596) (lf 136904835916005) (lf 136904835916005)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1080959575597416494) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022425976996937748) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 6936723451720333836310) (lf 893027) (lf 893027))) (node (node (lf 5167521805) (lf 1035923578652311559) (lf 5167521805) (lf 5167521805)) (node (lf 7010555477762724118670) (lf 9371981916323250487348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 1022425978875985968) (lf 123709085556937) (lf 123709085556937)) (node (lf 958515) (lf 855771896439357472) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 1008908577555300359) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 8855401027962940342330) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297449857048) (lf 720652912501719052) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136904835801273) (lf 114361826410556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127759) (lf 1117015861950873696) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 1144050653250650196) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 108861181181966) (lf 1859747) (lf 1859747)) (lf 3457327))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 10994520702000933650442) (lf 9371972905825460846638) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458688581) (lf 1022438071759241238) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194661) (lf 7969849206241004863510) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 98961684070405) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 1080976068271767606) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1022431477373730878) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7010609514903689986084) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 963882476215304197) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 9372026955618059157562) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14765670554) (lf 114358605185036) (lf 14765670554) (lf 14765670554)) (node (lf 1720444884563509310) (lf 7969930296323065118788) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6509830161) (lf 1144040757645852677) (lf 6509830161) (lf 6509830161)) (node (lf 12416589985) (lf 8486529217773582450784) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798886) (lf 84672327663636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227961))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 12685025421) (lf 7896044232040197341236) (lf 12685025421) (lf 12685025421)) (node (lf 130306960629901) (lf 1022413883174158368) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 720660609083113498) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 102263641554998) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1035951066443415606) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1044959922616074328) (lf 1761367) (lf 1761367)) (node (lf 136355885383860) (lf 104464745218086) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 4093911067) (lf 123154228576340) (lf 4093911067) (lf 4093911067)) (node (lf 11584825526706189451290) (lf 9150593979034708475980) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338135) (lf 7231799294908138962958) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 120960238452816) (lf 3178761) (lf 3178761))) (node (node (lf 11342749859) (lf 8855247898978539700270) (lf 11342749859) (lf 11342749859)) (node (lf 55531042054213) (lf 9372026979807314968678) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 7010609506107596963860) (lf 57731273498697) (lf 57731273498697)) (lf 3227975))) (node (node (node (lf 1384593) (lf 139647037456389) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1144013269855010868) (lf 34637770711055) (lf 34637770711055)) (node (lf 15973531790) (lf 1022421580024102948) (lf 15973531790) (lf 15973531790)) (node (lf 13577312605488510992464) (lf 114359544709146) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83572884127876) (lf 136347495350277) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916265447603) (lf 8265060181606887161914) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108004270019068054) (lf 7231790286609372577804) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783959) (lf 11811930160) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241624085) (lf 1008923973335646294) (lf 6241624085) (lf 6241624085)) (node (lf 4094124085) (lf 1117010363385823316) (lf 4094124085) (lf 4094124085)) (node (lf 123709890961617) (lf 720654012013346830) (lf 123709890961617) (lf 123709890961617)) (lf 3440925)) (node (node (lf 127005338443943) (lf 8264979110216524578862) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504451858438) (lf 1044959917515800588) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404841) (lf 127553281785876) (lf 132506789404841) (lf 132506789404841)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 8412679163596036030510) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 9932922900) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 91269531746326) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 1116988373152940037) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 918836583665713206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 15235153968) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 107762877497376) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 1035930177802911802) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680279) (lf 8486511182484352008250) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762043081) (lf 96766418878476) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 12617236540) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375563279) (lf 1035953267547095140) (lf 6375563279) (lf 6375563279)) (node (lf 17114325167) (lf 9150593984532266614870) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 990869989656068110) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260721))) (node (node (node (lf 122887) (lf 3539315) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 9150666020136072118318) (lf 1400971) (lf 1400971)) (node (lf 51132458639373) (lf 15234940950) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 107762206408726) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 1035926877187244037) (lf 9731956877) (lf 9731956877)) (node (lf 1450153) (lf 125351037141046) (lf 1450153) (lf 1450153)) (node (lf 48933972369429) (lf 1044959921273897028) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 120957285662756) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 1026932874152804428) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 1026932871938080844) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 9396011020) (lf 1810525) (lf 1810525)) (node (lf 140204243271870) (lf 118760409858116) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1335331) (lf 1117024658043895920) (lf 1335331) (lf 1335331)) (node (lf 104466222547104) (lf 8855473106447699329120) (lf 104466222547104) (lf 104466222547104)) (node (lf 131407277777063) (lf 7674566191972782178324) (lf 131407277777063) (lf 131407277777063)) (lf 3391803))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 15906349197) (lf 9150422829054728552500) (lf 15906349197) (lf 15906349197)) (node (lf 1062970472298815628) (lf 1022424878290599968) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114734831) (lf 96767358402586) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 8926167094) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 1035953265466703926) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1859678) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 127554489745446) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241345557) (lf 126450682986501) (lf 6241345557) (lf 6241345557)) (node (lf 103916399648923) (lf 9150611993433217990732) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051161) (lf 82472901722126) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293449) (lf 120960775323736) (lf 3293449) (lf 3293449))) (node (node (lf 15369314469) (lf 918829986595913774) (lf 15369314469) (lf 15369314469)) (node (lf 125907840311491) (lf 1022398488668962828) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 8117423157731438084116) (lf 66527500755017) (lf 66527500755017)) (lf 3342667))) (node (node (node (lf 1646761) (lf 837765197262700590) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 9371909858729212428340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 1044959919126413348) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 120956614574106) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 139646903238710) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 9150503897146556252218) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 7674701319752812838968) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478164998020239933452) (lf 1080981565829988357) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1548475) (lf 1080987063388209236) (lf 1548475) (lf 1548475)) (node (lf 123709823844560) (lf 91268994875406) (lf 123709823844560) (lf 123709823844560)) (lf 3408159)) (node (node (lf 1035923583082487942) (lf 9150422825756193669166) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15503777987) (lf 1022420479036063758) (lf 15503777987) (lf 15503777987)) (node (lf 132506789388489) (lf 693636812295585814) (lf 132506789388489) (lf 132506789388489)) (lf 3227993)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 8412724199592309817390) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1022407285433204758) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 6936804516513626652694) (lf 1958125) (lf 1958125))) (node (node (lf 783705509597364358) (lf 1144009971924451374) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369121227842846736) (lf 1026922976333217846) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 1044959920468590648) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 114359947362336) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 1116994970222804997) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 8486529196882861523002) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570696) (lf 846753702068322316) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 208914994790460) (lf 114361960628286) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6375858199) (lf 1144039658134208517) (lf 6375858199) (lf 6375858199)) (node (lf 12819341489) (lf 9150611998930776129622) (lf 12819341489) (lf 12819341489)) (node (lf 9003074085041039229124) (lf 5903633724897170210836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3506485))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 98961684086836) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 1022413882771505178) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974509) (lf 8117540252421261557782) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 1116991672560844852) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 139646433132598) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 1022438074980466758) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 96768163708966) (lf 958549) (lf 958549))) (node (node (lf 483355) (lf 1080976069681348684) (lf 483355) (lf 483355)) (node (lf 16711622825) (lf 1144026463994544204) (lf 16711622825) (lf 16711622825)) (node (lf 794717) (lf 6936642382528994508814) (lf 794717) (lf 794717)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1144046255808168048) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 9372026976508780085344) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 87970862596116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 1062952877965000844) (lf 8265060178308352278580) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14027382927) (lf 87967574769696) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 103364428267546) (lf 1958119) (lf 1958119))) (node (node (lf 14161240211) (lf 125351036895237) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 1080990361923141686) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 5903597691702104670220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 104465416306736) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764557) (lf 136347495596037) (lf 2214764557) (lf 2214764557)) (node (lf 105015911211163) (lf 9371981929517390020684) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 8117261024846317568014) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293461) (lf 127558113624156) (lf 3293461) (lf 3293461))) (node (node (lf 56628003282983) (lf 1026916379263418414) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026930679425286276) (lf 1022407284762116108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 107762072190996) (lf 62129454227497) (lf 62129454227497)) (lf 3260753))) (node (node (node (lf 10403029131) (lf 95666437783598) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 9150593965840568942644) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716473473078722576) (lf 1022420480646676518) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367919587536) (lf 792721501656055840) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 918836587491065914) (lf 5838921751) (lf 5838921751)) (node (lf 134702859460773) (lf 1026922976333430842) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882073) (lf 82472767504396) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 118759604551736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128795) (lf 1144031961552699397) (lf 4228128795) (lf 4228128795)) (node (lf 34638576148527) (lf 1080989262411497556) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709555343520) (lf 7010609502809062080526) (lf 123709555343520) (lf 123709555343520)) (lf 3178789)) (node (node (lf 3288670247) (lf 8412634127599762243630) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1022399588717477908) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 7010483406417541988374) (lf 136905372803241) (lf 136905372803241)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p32834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffa83ec2a705213ffe31f8a910c963ffa83dc643150e161431f8a910c3e1cec39a905106fa1b443768a75151a291c32482c9072e274407f81e7063e405c83cc7a920ef20ac40c4ff78c3a3fdc3dd50758a3e41ce27c8f589feb0e0c7fa507185920e041a4506f90ae1ed4396906d8d2a0d227ffcfff0e5941ae7d38848a0b718b482d871ca0d3404c3155067909a2002832c1ad0ad5418e36d864f0e5541863558532a0bf03fc18f505d871e3c9a82dc6bd0c862a1a82cc42100f13d9623885c90cfd3d8e7b18f64a0af16dc02c4f63847e09047b147af90721eba82ac7fb0f671ff43d9504587321cea81dc63d0cfd40de325872aa00b196c34248c3903e18723aac6570e691d3681d904510ae1d344248755118614dc2a490369187230c80250538c7e40ba802d0051eb940ee1bb88c320763ca2828c6ef0e6941161ca90451529413e35f8a6c8e8f1d1c425504d8e9a212438f504b84760e4c1b25049847618aa815d02b0fe5411e354873ca08b230c1c989d1148e194c7d95043828e3e84820c241028e0d9a81fc07100ea06d27f6c23506c11d5653f8fed207e29fc3aa837720751d5646187551e51230632b873a8eab230c46088bd072a2a5452388051d52215c1d383a50e9a3bbc78187ff0ea940fe0d68a7ea0770df481d503d8cb23f5a402c6df0e5d1d263a48804a07740ec4e8838b148d40ee11d83610d52291c1c78a952073199439e4755841615ac2b480b5081e048402c8755066540de5318a6d0c72409e35f871ca043035c085452389f2137228fc51f00ea148a461d037152a230c2a88a7e918740dc54a9027048208fc11d8627118622fc2a9902114ea051401283f508de1194245809ea06f409c3139038a04f40dc8138a9520730e5439d5037a04e198c54a50318dde0e5439c5027a04e40c43c850358d7e13ce31c902c89db13cc35384eca067194c36f838d0e5940c6357855314ea0b5416986a9118622fc7d0855114fe051c01283f51f9a13d428a8104a05f19643155027a04e4082815c84110b9409e2a98a7506fa230c45f855114fe051c0a284ab14da404c29685370a92298c35f8639204e40ac546902d8e3a3ff4814502b87f61bc42e3846f08ca0a2c05e809ea0531b6c327872ca04f197c32c8a8d15221b6c80490259ffa1c72811c5870b6540862a98f7314e9407e2c5865f07f61bc42e3501d8c721c9e35f8726a037085c10885a0a033162c2c781f2903b1d3440e861c9edf16243518f6f1f7e085c2d050178b9616ba80ac81710b9404e2c6858f00491f6641587d8a02319c4807c84b109a2092806cf6b1045402e3228fd6a013192c3965007846a1e42802c54514d9400e7488ddb02be3492800c5890c863f5a7ffc383148d3ff67f588569ff70ddc74a479186ee0d823a5c74b0f21205e42088169ff31b7c5234fe58e663f941384ff79056207a7fac2c906913fce11482c906a13fc609481049fdf128426d4fed8a7229b27f5c85910913fa6415878e9fcf08a41c382770e663f963c7882b10bd3f8e0f8866103e93f8602181f10cc23efa7efc33100b21d563d885b790421d52141c0430b6e0a0c0f9430b806608440df81da86030c04351830a9fbb12ac29740d381aa034c3584fdb859a0d827ecc0310d9603d27e6c6a90d5e13aa74cc5bd08363f3274ac2130422096a749ce931d32100474a4e93880e10347494fd7846a18aa7eac65f0c553f360218fcc81db03440764fd381a204b40764fd1812a3f3e11886450c553f360fa802307f93f2e022841b00f13f26755866d1d3d3f1e2c586ed0d613f1606882f701d93f0e04a864504b53f061aa81488f03211c3c04fbf8422010c0df81f484ff09fc7dec043042607da3e5c8450f953eee3738fb69f73123c03c4fb78cca0e5c39b4fb5867e0d0403c4fb38dbe0e3c3994fb1884a01e27d7cfaf0e4a21243a687b5105a0d2430d869a9f5f183c309869b069220c442087b89f5b033c0794fab80da14827d4c66708dd3e9e42c87b49f4b0b2436f83511f473e243964fa18d5e14d27cfc23f0482180e30185349f3b0fd40124f9b846a3e661bb83649f2f0b341844f9589f2159a7c9c5890b3d3e3e19c83049f1b107c3884f7f9ed61ffa1adcbcf1f1e0d6a7bdc0ff034d0d6e1ad8b271eef0e241b88f8c9ed312ac296435b8aa23dfc1ad88490e9a215c7c9435b9ed20d6c29f8f770e421afc5c24f779f2a3ddc35e8bc30c863dea7cac23506cd3dde29f871d0c5a18d47bd8bc286b70b341ae835b15161b047bb83730e413dde29b8f649ed308d41b082cd1ed22a2c42b86c10e9a212429f8f770e413e3e5e78f7f179e3e3c5938f950e9a212429f836b0e421b041bc8a8a9f2b215c5e785511f271cbc36f8ade9f1f0dac7c64f859f0a1d344248f8f0f6e1d1c42d8f918e5e1cc4345860d0e3d3e3e1a5868f1f013e362a8813f0a7e3e143a688490e421a2c347872f1f170d2c7c4c85b1f0f21343db4f858f6a215c1a586950e5d3e0e16383489f030d34309871e9eff0e3c56f4f7d884218227bdc2351eee0dac1ae837315161b340ec8f7984b60e8c1814f7786d60d84166837315153dd60d685689ee712ac29a4f7185920d3a7b7c2d303e93db61e184150d920f7a7b5c85910ad3da656f8f678dbe0e3c3974f658a661abc1b34f638a66180e25884b30049180630080770c05) (ReplayFast.packedGroup 6 0x44547e4910f0cda3d046c885ab04d628ca66cc66b03ee042403c80a11086279457088ef11e6336477885d30baa386e76d8e1b1c393366084884311e623bc57080a10536336433685d31dfa38f470dc1131fbd33660848ac90a4a4422421c8432232386a421d11522323c141898e4a8cd707dc335806d1086441c09981291d0238740c1817b1af2444c72b484380da446c88a8cd9108640840929111021533662e8866d13c233241358d91010b027c042862a908701b43188e4b108613dc099812f1d5637bc66c89e104d605ec6ce91131cf5336635a86d50df220f4426884b02c21c7a421c06d223a09ac1348d9d10863cac04f83a1010a01f412f466b83ee01e43358ac58a4a441a335c1092236445433585d10cda278471e826b1b2202e47e481871ea119ae08486b50c6219ac56286d7221213dc29381b30df20eec41e836b109a212c38f466b821219ac1358d9d0172210e7558e4b030e3d82335c6d51ea619ac0848e4b19b21ad44ed911d09ee1be4421882b103216b426c8f60a23b44244ed511ba22e44640848129220e19b477e86f71e99446688c8ebf1db60c4c70e5119a22a19b477e83131c79445e76b8f050626392c8108109024a042c0369111a2223aaa88aced70cda3b42889c083013d444600c809f221f36740be8e7aa21b079c2e88ed69c373af476c83131c35442e0f380ff1c2d44267258f5b09aa3d82706c0ff03ce383270ac1e71c29441e7788eeb0dee3b6a1e3c3fd0b1a0f1c35851058c52090411f86b1220712b42578024a203193c2d750ff846202f406182931f7e097287ec69f0d4a1c4287dc03f00860a4a87cc6c90bea1c4287bc53506be18aa87ac65121db1b6c39950e98b1e18a40ed825c857b0af424650e39b1609ac7674f8d8d923e342cf50a58dd613bc35087148e37007485247198e321a7438d50e1825e04b438d50a78a36429a838c65908d53fde32c84850d09123632c848d0d09016e865805a8f6b212442c87b520e1016e01880332192016a486c38706fe23da45ac5870ca21b8c87a445b8a8a235a02dd0e9006a42cc878845b21c6016c43888b5114e231c31a86bd0452243202dc45b21e2016a486c38721d9016e87190e9006a42cc02d8887122a268415d90bd070e194c86885c91f06265c3dd85870db620ac40c85af03ce238202dc6c121c643a4017805b001e00cc03486351fee07c486d890d10ea227444682bb04ba0e0c327822720dd2436874890d06fe0e34493490d80b601a400781f121b643a4017803312193fde7fb8872a1b315b4833d06710953fde87190e91fee23341c388f69fef18d436090e321d200bc0198ff70ca60aec12e822720de43a4466445ba1d243c401a90b300b6003c034837d08b607c486d90d910e222d445388b90b0a08a4164834903ce1b8c32887bb1056438286cd0f121b2116a870c78f1032196413890e10b5d436602d8069001e07c486d837d21d200d485990d9110e24544cb8f830576161c0f386e30ca21eec85e882b0b9220642d750d9858a1b041be90e9005e00cc01a863521ee21d415d825d044e0d243da885910921c9429b854721b143de02d8069001e07c486d837d21d200bc01990f3121b3fdc15d825d044e189c34284890ca618d4360906f121943d60f385ae921b245c486853f205943ce3738754a1e300bc019836b21df0aec13150ed8ca641ba875c1191fbd237647f85411209116e874845a89c71a84271871488b7228c1be803521661b0446688e110e63e0c31a87b510b2212439285470a6e116c46e4ff7806a42cc4d082bb217a43442e48ff7136143a6019802f21c9116e22d88d2a1cf1af431a871ea1b7162c86d50e5857608d412e50e38dce42fa870c5c905321a0286fceb11baa0b9477a445b805e00d4249845aa1bb054c61c446d8cb2122423648dd8a7e23727c1c2291f05436e2f586e92171436622c887aa1af36fc86acd1102a63942869c65909121a12868c5eb0caa1a02837c71f1fd73fac8374ff78c6a1614360802f006a249c7fb889d04520b1c1a487b510b2202442485950e4a14dc21784591289413682687b489c313843584ff7924e227411482c7069219447fb50cf85ae1ac2866c22906fe0d22865c02f00660aac118825ca1930ce4863c37b060143163138684a1873fa43dd50c18cb2122433f50bf8cae1cda85ec02f00661a04313825ca1770aec34050b98caa170285bc6eb0a261c4285ac65b05661a02859c5890d9217d42cf480f9056203a858c64f0b5942be41c875300b142b623f908da11a0162849c05921260732855c80d1082213a854c12700f11d864228760a14f147403c482f909a20bc34d475b908e1d6a852c3fd08dd428e28e90a1893601e23d3c8410f4d20c642088310d351fde41c87f6a13f41dc3dd509d8266031403c509b88461c4284cc0c700f1425e0d583baa12b0df41dc4985930a261c03c50938f021d42848cf870f4916de02c85b70ff142368468752a11f1fdc846c8390fb9422e1d486808f0720e43c150899342268c03c5087817a01e2842c13500f1420e15983b8a1030b0415f8078a0ff198c39e907b8d4e14b2832c53f20c9417e376865d0e6d416e372905e845b08b40e64fff90821fca531ca630e9a295a7fcc135043e032403c47bf8f861efa531c64514c641ec54a854720b6212442c88571ff2)) (q (ReplayFast.packedGroup 6 0x16862c485a08b4b16242d245c18b1617122dfc58b0b8516ce2c585c08b4f162c2df41db8066076a1eec03507b90f6e01a83da87c300d41f043df806a0f7a1f1c03507c5168e2c485a28b3f16242d3442f8c7642ca1a9c63f219508ae021901881fb00d47b640998132187c07e822b1c1a2b944f1810908d611941fe801d0046027c0fc80b906a61edc70e8eef030e3a021a9ced51cfa061c70b422b81fa0d4c115861f04e50fa627e8f58845701bc11586091de10d4e30f8e0c84eb0e54551427388d6174c232422b80de19aa07ec61f15be2b1c4f1810915ce3e0407e822b04e62b942e6864315b109ce5638ae70aa6386c777422b90be20ac40c861f0dc219442c385b303c70f9423240fd95be278c5738f8110be20ac40c885710b220ec37086510b0e23ac47385ad2202077c07e8ae50d6a1be427f84d709fa175207ecadf0b0e278c57383910c3e1b843288f8110be20ac40c846b012e44040f181df0b5a0fa43c788eb11ce1bd413a8edb1c3a09cc07d80fd045600243a187b3066109d647388eb15be1b844f1865115ce3e0442f882b1032161c2d683e72202077c37a90970c3e11ac40f885710b22124404862d04ce187413a806f0c86181213ac8e900f2027c2fd807d15b21af42ca871d079614dc2178453155d026656f8ac70dc2278c08483530b3e198c57383910aa640a442e88410fe638ec2e4871909ee38540848adf158e167c3318e3b13c62b9c1c8902910be20ac3c786f50ca223ac47384070b563d0476d8e1d04ea083c07d80989e83042456f8ac70b3e198c71d85ab080e1bd447588e7041a3d0403781f7221e3b1a7a0c10915be2b1c2cf86631c7608342d5840707ca278c37a86e10ca223a403c8f41012e119a7a0cae70aa6278c7f38aa30c4e23ac47391111ff602d47684e3b95ce154c71d8eee813302647ef4e3b91ce23ac37a89e315ce0e442c3902910be20ac40c86e12202077c32885ad07ce425c2a988e904ce441c56c85fb00f202848884cd987760ee41bb839a958b1524296459f95be2b1c37089e30ca2161c47588e702122b9435a866315ce0e44814885710be2164415883b1032167c2d686f90df6440409084d709fa077c2eace3d1e8238722cfcadf13c62b9c1c8902910ba21043f98ac70aa62b9447481090b3e17540fb80791d8e3b3c37b910b0a4e3b4a2eacae51c762b1a2cfcae515be173456c85c9158e1b8447481dd0b562b14135822500f2175437b8e14844b075c112435395be2b1c37089e30ca2161c47588e7021233642cf86f51c1a2b9c1c8902910be20ac40c91010b5a077c1f383531db63b9c70e8c9701f63f7c05080a9010a35e21a9c10911ce23ac56386f513c62b9c1c885870dc240a442f882b103244040ef86510b5a0f9c84b88e904ce441c56c85890bf601e405083531c6a442477d4353873611ac31580b906a60eea888ce4922123c0a885c39b03660ddc1dd5107a052217c415881f10ae216440485870c6a1af42ca902d0c3a0f2c29b842f08a22aba84bcf531e0a3bc48858e4a9f030e442a990f49e9318e45574ee3844e08a4551837704b53b5e1b590968b3f336456f8ac713c623a40848ae50b3e1ad40378ed70c021624042846a9daf1b84328858719b63bc472580851b3a09ac76b85af03f2204c011885907fa20ec7a484d70df1336666c8ee3220e3afc64b8f80a20f1bd456388eb11ce0424106910700de02840fb8ed11d8e385c2089108a20f083437a8adf158e1b844f186510b0e23ac4738109220e383457383910aa643d442f882b103216cc1f28407221e07e400d809f08d1443e7688e17221702d4884c0fb1fbd441e7638ca11f0307e40e1862a8e7f1cfc0044f41816a210a771ccd9158e23a4572859f1c77149456f85cd15b216244748e3b0dee3b4c7df81f920363ad400f86cd01e229141728de69c773bfc27d8aba99b32b1c66c8e1b1c1a2b9c2a98eee9c37172438c84f715be16ac56386e113c609a47068ae70aa643d442e88410fe6385626d84a115753836373873499b32b7c0ee85c911d22b942cf85cd044a075c56c48f391e602c405a8e9e8ba7027c00e83fc8b3f18242e981f7021201e42cf8cd9179a2b9451b8e0d175133663048ac48b3f04240fb859f179a2b9451b910b1751167e335810903ee167c4f187b71d8e1bdc2928ed28f6f2b7c2eb8ac7041a028413585d50f6e23cc08e80fb1c1123ce47588e70ea701643a988390f2a0a8a3dbc0b908d517567128d7d01723a140c38f028b3f19ac08481f70c121edc4798a310baa17342d58e25186e28ac71d832307fa273c1e186cd0b3d23ce0f3826b174603fc7128d57064602e4545884b86f60eea3dbce171d8e1bdc7698527036639f40c38ed48cd704240fb86090cd62f345728a37175203fc70a466b821207dc30486b50cd62b7c56389e30daa392c76b826b04d236748848f2b017213dc75586f902f620f473d884d07760d5442587b706d63e045514843880642b2335c1f70c12445a2eac0ff1431174e0fb866b19b201b4086884313ca2b8447788f31e823bc42e985d503ee3afc77385ab1dc60ff400e8021013e042c6bc80a91c353d0688a829d053609ac7a0866d0ba63f7c77e4f419ea63c146ce8fdf013e100c00e83fd1e91210e036884320420494085802100320ff404f8f411d02395c0be8d789e83) (ReplayFast.packedGroup 6 0x17ec2b4807903560aa41dd432b8dde3eda04ccadf13c602647788f9515a2120c5578fd315ce154c1c88ac71ed20cac29b86eb15ca1ad42794fd39f2a2b442418aaf0cc63d04461873b15ca1a9c1be852d0a6a2aec29b813904eb1ae431c82751f8b08a47e94f958aa2153c5738843158d3bc604c89e315be3bc45728f9509062abc7f0884315ce0e4435a86391f893f865638ae51576149427d8f589fa70dc43928fd1a0d60d32195c4ab0a5a14d42b7832a9f2b3bc4133cad104ce2b921f4cad115ca2b1c29383e89e0b031c0da4ef1813223b44748ef101ef122c03c8483155e03dc55d83e315b20f4479e4ef181322b7c7a089e315ce0e4487a88610e922b4423890649dc714e47ca40f78d9217ec38987190d4e15bc29640998132210c07b4ed79ae206146ab4e3b8442181270dc2b91c3523ce25585350d6213d406e881e90871bbc46140f78132278c56f8ae7072203dc2a88ad1095614b429b8549157640d4557432b89de077e06b810481ef026456f8ee301ee3ef47b78ae513c62b9c1c890f510ba1f8c42f90770d6a0cac0ef45d98a723dd2195ce3b1c2a3b5427385ab1e8d077e57386db13c60e4432888e71e0a3d4c2d785ad1e561be40ef83a702423aac0598565108503de7718ae513c62b9c1c88adf21ea217c40780f70c3e188431686b5205a190c57289e315ce0e4456f860115b217342ca8f531e5610cc1cd900b155d099e55d85290a023d62112c6b90a021be207bcee315ca278c573839115be43d4430874910b61d1c35a80f715a22aec2808ed681ef2b7c7718ae513c62b9c1c886db21ea217c83b885d0fc6026407b826715b223cc2eb85d9044a1b345228e150d6a239c47584f70dfa0cac7778f51016a1d4a112c9e315ce0e4447688e90b423efc7948225221601e2479c6b50ca223b44748f051ea616bc2d686f91de2082c20181dd024209ac47982251b3a02e403c42678db619442e691070b5e099c77840f795ca1ad41c88adf21ea21843bd885d0fc6217c83b86db0ca217242d785ad0df20f9427b80f715a23f062808aba835318e429e902c81ef0e442768eef0afe03dc13581ab035112be27684eb095e0412771c09913c62b9c1c88adf0dd62aec7e88ee30d7e3f0447688e904420ae403c4fd1957618b435f8fc5a05a3f0e29b8f689dc72aec37589e315ce0e4456f86bf1dc63f0638c87130a261b245688ad90a723eb631a902c9dc72b7c4f18ae7072243d455d86eb10c21d2442d87470d7e3b8c364871509ee144c5688ed78a721c8476b85689dc717244f18ae707222b7c3288ad90c0a441c10e8ee29f031b24302427387a2165207dc6350e49026604c80fb158e23b42a98ae70cc611ac05d827281f7026407d8f6f15ca2b7c7c08f610b9a2b643218adf15ca173456c8f6f1f7a2b7c4618ed50d3a16ac7c98e0d1e8d3e9627e86f89f1b08a41a84f81821238ea7b7c2210c1138ee4f18ae707223ca47248e3b074e366c0c18ea881f72b1c07d8f6d8aa63d0457340fb81f63d0637388c29d333ffc26d40fb8dea026456381091d32278c573839111ce23ac7818f291ea2392410783a7082203ec71d8ea91fbe02946cd4e9993c62b9c1c88adf21ea217c83b8099158e1b8432885ad07ca119c71dc8ed11d202ec70dc2b700f1026647680989c2b3c0c37b8f589c1b0f0c1fe48c38cc61cd242cc73f0e89213627d86f8908700f44214085807e0212423c2a921fd21162c490e88e37004c38d48418932428a41fc02f1fa120e60178fc2906f16247c6483587063e92419c5872201138e35384e2905b161c858482b8c7e43ba414c63f21c908b6015822c9043010c7b7481386fe3fca406c12d1f89202e03f8fc08b63161c2d845958b0a16522d6c5870b59073601581cc87ab00b41ea43d3805a0f4a080c039020103a601480e883d700ec0f541e9807607a21f6c03d07d90fae01e83ea87df00f41f745af8b0e16ba3f3c84d0fcd201e426880a8eb321643ac47ef90b2204a3efc8590fdd1e8e42c87a28eeb21643ba479790421e5a3e8c8210fbd1f3e41087d08e8320e43a0476590721d923aec8390eb91f0e41c87ce8f571f0c3d547a18f861e823bec7c30ef91dce3e187728fdb201c3f647db900e1f6a3bdc8070ef51dc640387708ffb20ac46147e9905620a23f1c841107d1e76420879c8fc321043f447c190822032214c7c108511f5e3e087e08fab1f043ea47998ffa1e623c4c7fd0f111e163fe87848f8f211c3e344a9908a12a2117c845045d1cfe422873e8f0f21143c3469b906e1a6a3c6c8350d351e2e419869a8eb320b434d44a98fc612a2214c7d7085108be3c5822e8eaf1e3411740598eb201623a8c75700b11d3e3a880588e8b1d3c02c40098e8a00223a0c7410011215e3248587202d165e2c285968b3316142cc42bd8c7e0af240fc0411fe120662c590b88fe7121483847b78c7a3fda3c7c66520890a0e10982828e8708447f0466b80863f8a30ec5892035175602090208ba700c47e945c7842e3a62076c03101d907c602181f083e7010c0f941f5808607d20fcc04303f10ff602283fc83ef010c0fb4095805e02520e3c58f038d0f262c683c881e700c407940ef806203ba2e2c58b0b8d170e0188fac820f0104083410b8082042a084c0410211027e01f809e81e300c407841058082041207ac03101e9))) (q (q (ReplayFast.packedGroup 6 0x317c0c28732a20f120c2a4857ca1731ba487481b31f82429c2f987129fa712843f08fff0986441c1e88ad88c3b1ba430e4adf8956144c35884ef15be1c5270ace150e290b7635f84db0fe21f9c3a382dc9f2b026488e8ae715a23f4c35986a11f2a14b429b90b915ca1b4c88c912a82ef10d4429877102ed44ae572865f15a22aec2808f590ace147c238912987f6119285ccfd30d42026488e8ae715a23e5429685370a6a1acc3648ad9157618d438e88491ed642e456385d50dba44947249127830a1cba85cc65f0d421a741fd85a70e1213aa7e9c09915a23e544798ac7223a2b9c85c85371fa62b9436986b522323dd627e8f7491e71bc44794fd395a23e5404c911d15ce1ba44798fd2a24b1afc36e84f9224744642b4512186ea3f6a479c58b09560fec47984eaa23f0f141ed511d8dda197439a42d787260b5a88dc3390e253a661f28e98a05740ac26e4fd3958e1b7455d8ad10d7e14e488c8ad115763f4c56347c38f861f7288cc8010ffe1d1c7b591178e3a1834395511587a218dc36184a109861fac3f2880f0fbe165426d91018b920f942d3461d8bce170216ec2dd105d17062d385c10c3e198430e910103e1444e2e484f70df144467fe871ea21f039c176510b81ce0dcc265872522131fb442942dd85861afc263872501c60dac16e8f8f1489441e37485e70e221c4c27b833f09b60f942d385c10c3e19ac880c1bf0b4143fe38f906b069543d609f8fc4a1df085c30550e98a3617c438850b382f638d2839c21703e12b7e06c90208133026403890b3090e2b7c80d8ac70aa62b9c33188c30e7611ac3538535072e09d280dc0751ee60fcc28881df09d92b7e8598abb0132121c03b8adf20362b1c8398ae509f63d6420c84271e8e11947b086670b5607dc76a5073a0e642ca858c4bf1bd9406e8598adf108612ac8588ae715ca418c42d87470d6a406a872c37301ce374a858d0b10131432e1b98724a17314fc7ae50b395a23e5404c807500e206d41f350b180ea1bac28b84ab09de077c29a50a38832106c38850978fde20ea7f0c3390e313db67518e9b09ae382241bc5f9106d0fa632083d91f2509d6041809e81332b7c04c832107d23db457286d51fc209d45738553158e3da429b854915762abc35c86391e9240b4427838907221f8c55189e311d6199c8008ad884eb2b7c7b68ae50daa0fa404c832104ea2b1c46186a7157614b427d86b90dfa3d24822c747107909d67b68ae507d20cac37789e30e720df4255852d0a6a14dc2a48139157609d45574fe195be3db41f480991fc2210c573904520c53f865638fe10262049c09a8ea91c923d642bf818309ae366c22f8f469edb0fa47b690739e822b9c56f906310b61d1c55d86bf1e9241962a28f5ca08b216c3a38f691e921afc55d4f6da08a3db4563504587d20264375851309563dcc277903581ae408609381049c2b3ed47e085d7891615fa1f4c09915a23e542eb8ae51c2a2b9c4218ac707d213f409a8f588baf2b447ca809915be3d04573906310b61d1c2eb4fc183663ed2742c2230c09385656f906310ba1f8c36d832115ca1ad47e086fc91d71adc2e686fa8baf0ce452286c10a7a2abc29f8339148a1b04390871d0c5a0dac47688e906720d047da8a451c36024c1b7825f046a2a8a16dc7990ea10b5e11d8360835f0b5c00d814881332b7c2c38099035e175c4758ac70dc2154c5738f4111862aec572869d0d521a9c27d84a10d7214b429b85491e922abc42787e10fc620c426384c30dfa0b6c07183d1148a2b640ec830691d701cc56f80f70a2a210c572860915ce3da429b854915762abc35c8639205a06340d887619d563a8c37b8e848baf0264086806d00e62b7c47388eb1e061d8457286091ec2385410785d7026604a47548e4902f6060c0c28e791b363ca4041809f050a099477780b105431d443cc82a08ec32b7c04c81af0ec22b1c370851d1e821c647ac8ae70b92193c831885f20ee16b426b8e49024a048c2ea8ea91bda052c73c476180e61d8280bc5cd04e718dc1394ff383b20c0a3b0c0f70a2a2b9430482679c2a3d820d7c09915a23e541338ac7035e2b9427e8f5902660f9e0d68ea8835f3e5456f88e711d63d045738abb0dc23c0c831885f20ee1d8437a810d09f212847ac8ff302660f9c75481af1fbd1d8610782011065176608087610e89099e56f809901ee2b944218ad115ce2aec7ca906310c21d2428085d881ef1bac03985190e323e0438a409995be23b4474809904ce3fc45739017158e154c7f090630cce2aec2508ff307ca03dc23250178132099c7f88ae715be23b4474901715ca40847b48f730a6e152455d8aaf0d7218e4816837d0712067c55181450562041407783b31b560dd40738a44a0432b947f88ae715be418c42d87470d6a12ac80dc52d1e9314dc2a48f490e39405e80b8266a033035c0a450178a2642947fdc10501ae3dca7fbc48308c93fce370885f1fe62172158c2b1055a01e27f9d0771ffe20b426d85c9055313dc38c426795a23e54133809915a23e5456f82a9158e2b4455d852120e50aa67ca8f4115ce418c42d88610e8e1d241544ff1872e3f9e332873a9fc714fc38e4fd389f21762778c59509861fb4408453d8a7a13ce31c871c85531bac55d8f9511da23a435f85390e3a1c8431a836b15b21b2438a871309ee) (ReplayFast.packedGroup 6 0x2764365833922f20c1450385d5244603fc70452459fc618c492592530a6e15142a38a0b141227ac4fd8371247a1c7c4e586b30d6a284492b864110fe220419c92590a3a491438985fb20b212540498456a4b3456c92bc6a71589494e391871d06e21afc4f5524b8c62492c1b587230e3e151436083751395492e318924b0a6e1514929871f0d661b044e58a0b110221fc7b1814503b24936166924ca4a7151429b83731396494c50552558ef6069a929c2cd0d9a220443f81d91ec649460a2924d9f2e0c0c09680eea49718c438e914d0d661ad435f89cb24960b34926524f83b2190c12d524da49a0764505524d86720c0a925c2cd145a08d47bcc6431ef149264038824a3c3478442e52478bb616527f9cf6b0e593f8e7f98631204e284435a8fe29fe73fcc3189027248227aa922c64108a211647c980c30bf617e403c524384c6097c0e882370049490629f83710e4548fe35387169fe718c4813853f0e461c7435986bd0d82282c4e582cd06d60ce47f9523d8d820dbc38f523b8392096a91cc4ab0d6145663219158a04f14e4813523786b62eda3d5c8b503ce206c3d5831ea3b317fc02d80788e071c2438186b08207007c00c810323b11d7e069922280ab015402b832f0ebe03a291ac2e5039948ce7ea83fca463036c06c86b0a45f01f405b8095013e48b63338fcea457007c7e952298292453c04f5227819a03a28b5c60522d6182a912c44f0c551d7e3d9875ea44704ac0774787824e08541a1459b8f0e07a4132809e888b166c22283dca4431c3c21386070b3e487e387920b243b18ec303521b8ade1a123b5c7d50ed548662b28f58a42f032424e521580da149a909c44b09394846331846aa41f187c22b520d8cda3d821eac5cb07a9482e3878608a413035c40f520781b20d9a808c6312021481607f91bd1c85480e11184270e1e182a3c5d0770f1548060ce8dfea3ff16741ef51fd81ba1ac28fdc1c103b5084610881f0a3f3167430551f7899e14828fac0d101dd47ce3878342a3e301fc04a46978f0a1d7a348c6910d2e47be3968f899f120d228f6c08123d7030c04a51e98432076a808d0110e39479e35f85390e41416601a9058a3cb16741f151e3895613ba8f0c7e30df5477e306872ca3bb1d6441d51db85923eba667d0ab0b29321665e8c850b56333a8ecd10309dd442e360910aa02b1b6c81490151059475e35486af09dd475631a8fc49c1b105470651d38fc621728e8c1b90399473e7c983e91c19473601a802f08a9472e1c786df22f53dfe3988f7f0ad547262e48718a38f0e3c04c51c5825e03d28e1c23506c94706099852100e206d28dfc2d506cd468e4248f6b234546f60928108a3770c743d1c7a30f3546e63ce82e8a36f039c174517389f2128429186c701ce45ca8d4c4f92352148a8dac6b50e414576250915ca3670d8c1b286a90c4e1cda8d8c4f90ad146be31b9184a35b18e439151ab81ae041a8d4c5690fbe1ffa8d3c2c506394696369917aa3473d9c04c4fe58ca63f928d0c65f0de20fec2d3519f884e182a8cec3910e5d46661c89198a3370dbc7c151998ca61cc28cbc6bf0e41465636a8830a32703140da51918c260d3a8c7c37121cd46363098722a317184c39251898462097a8c3c231052946161e88598a20b0b348828fdaa3070d5c358505b83ce416a8c0c7950f5e0cca8bfc63922f545f63668ff2a2f71c747fe872ea2f3144c8b150e98e721cec35490e8a2ef1bc43585175890644a632f91288c3b1b2430e5173898e45c63f387f0a2df1b9c39c516d80fa00928b5c6e90b8945a636086bf14d5459e3298a30a2cb1ba48ad514f8726453a8b1c6eb22b5432e36090ca9ef307647bc8360a2c31b7c36c8bd2a2bf1b9c8ad515d81fe13ec26e513b859244ea8adc6cb06721c528acc1d90b41455e80a88b4a0f31b8c0f388b520f20c6a8aac2cd06c5454e1b98a92a2a30e04597424184820d928a7c23b224145361b986c10e41452e3f186fca2931ad435f8b8aa28f1d6442451458592416a8a1c07700e614a28a0c1e71d9d44fe07f86e50a471284291513d8d6a14f289dc2c514a93e3e3658f8ea2730b241a551378252042289ac38b070227d2899c0bf08a944c61b9837114a938ce07f8e32a25f08540fb512d80de01cc0da512b8d3a1a8c39b90e98c4e0d82834c147028a0d7c83450b980da1272846c13f0695390616683049b2739040c18d929fa704940824f9583b23d26321859e9d330e5416e4e158cce18aa56fc4a109852b1e89384dc95470b34358447d8822083c846847c91e71d1c38e47918c6a1af438e42dd846a448204cc099223a2b9c7ca82dd0d3a1a843c88553158e197c7b483fb09d615bc232479185ba3e5404c911d15ce2aec3508ac5155e18e435986a30a821c744248f6b11e62b94369872f06fa0e241c88aa313c608ec3c848f3955e1b243658ad9148a0f440738f3d1bda0f8c03a8fd885bb026488e8ae715be0b7455d48ed83a2096a16ec2dd15ca1ad404c911d15ce1b4c7ca865f11e62b1c27d84a11eb241947a4856f109e3a6423242dd81321ba47ca90e911da23a416e4c5f826201e256fc55311e62b1a16ece150132197c47488ed1f2a1ba455d858b15be2b1c27b851d021242e48838aaf0a8218e425086bf223a2b9c36e86e91fa6445442e8ad90c3a0f9416e86151862)) (q (ReplayFast.packedGroup 6 0x1549c28b7b072214dc9b681ab27163da45b38107156a1dec07f81571b4901569c28b7b0ca614dc9b1936d03560e841d383a50f6e2ddc318938b1ed22d9c8e081070dba4e249428edd1dea37549b28f111c561b041058121019a415407f8054a71305749c4538b8aa63da45b353878a7e14dc9c39362a7133dec55a53878a5a199c3558fcea70b14dc9c1c52d26ff1a9c4614f7ba6fe3dea9c0c2cd06ea3e3a9bfc77d10c63eca9bec64508b14dee3228450a6f336346a284bf1b294dde2a9877a820f04940839375896614b29b9c45308ae190495440fda02603f41e186b105a600929b8c851101e1662430c12503bd1dee7b38f7b0ef621829b7c69d0d520c129b6c12b01de47d406a8532a6d7007401084b1029214ca9b4cf1702de37b29b3c63124794d9635a9284a6c7151c2a28b34a0af415c3fc850ca6c3119c706935f8cbe11aa9aed34708c947f606f91fca68b0efc9a2535b805a102482b5359883201e2975c0c325d519e621286430cf2182a9abc571026614a2131c42726a9096612c862304c51dae080876b07d94d560999318a6a7167430351f3826a47ca9a8c5bd03e94d3e21083dea69b106c1fe52ada55a076a9a5c1350e1e109c2925349817e02529a3c3c3082a0f6a9a2c40307d54d0e1118078a68317d499fc63b0d014cf603e80b701294cee10e8fcaa673198c39d5337884615d4293533580fe20e27d5c0d11f554cce006801500f14cc6005801300f14c9e99380eea65f034c077532d880611ea995c06d00e214a2994c0f1264f3f6406953258dd61ba41fe42f185e2076a991c2230c0d4c8624590a6a63f383432f85b28103020431550558a1e4154199531d8b3a0f728ffc42123fd4c6e09491aaa63300bc05f8078a62f1184315531588020efc1f583d30f8e1f3239ec6630e79430631d90c0850f118c315427d84fa0a1c315531380e601d42de8608a3f310848fc531180764c3e3a887b3065907ae3c481eaa61b008c0ed4fab825e03ba3e7c0711f55000e3e7905700060faa7d8c0c91f614c2e016840b20ad4c2620e844307b50bee17d8c1297cb2f940b2814f17b54c1e0ed825aa60b165c403c80710294c0e0419012a5ff18a497f4c6b980a31ac64c82e718114c060528bf8a5ff09848f4825e96fb17445be4cb78b962d72543ca83150e17445424cb5996a32dc2048cc6a5fb0b9c8e852fb816e01f404f4be5988605345f24be3993205945f152f9806600bc13052f18c521ab42c4858f0d3e097c12d8c7725e14bde82b86f70f620cca8f4c5890b1e47a297ac12f0a514bce05a80a717f14bc618281daa5df048c976c0cf01dd30169768c0b05c23012976c2e305ca31b2975c44b012931c6016802b18e132d6208840d19694ba60dc9092a5cf4b9c0b0814f18014b9e605814b18852fa605580b317d14b969728be502be302a972c16125c94b5e312846485ef0bdc96b52e582ca2f5a92fd25f0ce14b8e09a84190a514b8633e8e84a5bf04ac07a52dd82ea1dc43de4b879702172c5c352db81a203ca96cca850b9a2a2a96bc5890b1e333296ad2d5175e176c5db52d58b9a17445d852d38032025261dcc4118760b946004c578b26315a5b5c03d007230a25b4c5890b162dac2e68b68a5a31a9435584eea59f336c66886f719414b362c4858f259708740ed4ef18c6e0f4477852c9997212fc66852c78b1216341ef52c580ca01bc06180c910894b0e6688cc90aca319295ec41d07b9327e1898c1c98ef00c495e4c1598ee30541728c9e982704b407a40618b12162c03180610c092fae9618beb02be304a961c16302ce2f5a909c0c324254b0616d829ea57f0c2c148509b8d4a1a7c212909aa1471a9434f90a2999b086c0ed4cc198a2312c1728c029867330466684d718654af6068807f20254aee2c4858b257301d40398604a56f2fc40af8c18a56b192c369872ca2b31b348ac45b78b6e1422959c7c308f54ac630f862305294abe3e787f8a55b190c7c952ab88321492954c3c307bd4a9e918810aa54b08540fa52a3819e048c08352a185a608fc1b0529f8b8a41cc2d3529d8b3e08747c9529b8c8a098294cc1470481491e35b9246a267031c89952978c7a125c05f84568cf702e413a46778cf619dc31552958a9214c28a5d14b10b94a4e1ca88c0a52315fc0d881b3251a17f4947c687075e1c62946cfb500f217fc38c528b8dbe1cb2944c48522514a1e3789104a4cf195c9335285a2221caa344d0810d0f1a2430f8686a507049408352818e3a411437c527f8dde1ce293ec3fb234249b427a85c5103e085c00f81f0824f049c084527b8fde212293cc8510fd219ba93bc39522dd49d627b84eea4e712ac275527183a24932937c38f0e5949b61fd86f109d549ae321825ea4d3176c37c4fd58b163f52858cf3d21623d62933c3950e6d499642e87e30df1498e3968619069112de3ce87e310620ba425b86fca4c31bec92fc7e3104d497632b9050a4b720f437d52598a261c5292bc64b0c6611cc33752538b920a64338524b83b2491612d8261057202527f1c48308a122067f18631248a439c35e836b06e60dc438e85370a8a151c0b48880a24308743024f7b871e3dea440c6bd0c62192c4e589eb110221fc50489fb046a19141668f63224205141be89d90dbe1cb442f880f0fd2492c50885db0ce2165c14c923aa497) (q (ReplayFast.packedGroup 6 0x52a627d8f22a94f21247b58fa724c5529630c834ca2274684889926ca94718fc12f54a18c9e408aa4fc175031a418aa4ecfd10e41526e2ed8baea9331c74a4b86311631525e1b88720a2031b5c27d84a11ffe1f8c26d91011099525612c864303b53e0e1b78f82a927213c3c854918d72501ca1f8b92a91f0e1491e548d8a8213caa45c09504b1522642e8804a90f13ec2a98f58a90b152c7b45483806600c4184548182723dcaa3fc4b7109d51f66f58f57097e3ceaa3dc6530e5951e642494779ed64ad27f9c64b0c62444234dcff310911a4632d8fce8c37186c34d88310f7e2174931461b8c361a427c1d3b91f0551d66c1818b1d19412632d9048a8e73c4478584bf1ba94f6e32d93daa8e3106c276546f8fe61edaa36c147028a404aa1dd38b287551ae3328fcea8d33a9c6f5815f1a69519e78b8d83033a38aaa32c48508a92d3638e87910c722d32a31c79116295016a02929ea3bb1b5c8ee884ca8c3107c1f1545f806a00cc2cf542d894250b2a2ed33d08d5516e37c84b90b2946562c391948f431e8442a4faf85921afc2508faea8b3144c37591e2a47f1a8491f545781ce231aa2ac66708d5514e08c84c6a8a31a8c35487169f5f1b947d7544f8df212d4923544d808601142e2544b8392071a8edc6d923b5068e07f81a2896f1b6416284b6a89319242e886d50b5d511e4079436a88b1bbc939443d8c2e10f2a21c6411f25510658f915914a550fe2e886d50df550f64f691a113e54f5e2c393d6a5a701b496940d381a603ca867c0210046433aa1dd1fd029150e636a85ac909b1ae442654078d72501aa1bc3d1248d50d609c8530a867199c232484d8dae2132a18c07500e6182a9f8c5b327e217129ebc6e11061497e31785db24be4f5aa17c65d0dda16caa16c4fb098d12de35c84b6a857107c1ed54298462509e2c486430c555096019802f04b1508e00e802102913a267ca915908420f6a702c48308ad34766e88d1d02be3a22700cd3d033a367a6b5cd6b033a38026b6ce05033a35b26fecd671bfa0674745542182d605b4744541f9b0238a46a5c18b1a9536060c381831b0133e667c816b283b367c6de819d1a7933e66878cdf033a33e2a0dc12d23e9506611a82cd06f20d9a84bc1e7212d505e7cf94159f420d9aa09c6a70a694ea62c386e303ce4ea2a08c6eb09dd503e0408094a48b491403f8260a4934924338540d883e0f7aa05c6e90b65502620787d780b21f5c23d461d8d92179c30e85a10b4a10541e1864107b5501e36b84fb0df9501602283f90049500e2388452a803199c1484fb99f7214b29ffc5d117894ff612f933d051d4fee9a38f9308364a729fcc0e715254fde7e693f5903e13d29f9c3db253b4a743048f92a12f1b5432485d10b5e425c37d4f999f3e3e629f8c41b0c154fbe15d8fe98c7e1a123d4c2290592079c18d82711fd21ea2476c23311d94fb6093810902460c129f5c63d20d12af636986df15794fa631a86bd0b2d4f9e258852c9f731aac3154495892a3ee23dac7b50e3d4f9631f93e3846a096a8f0d1e125694f86111860a8e6f1b9c39b53df8b9a22d29eec8490c324ed29edc2310c7e18aa9ecc71f1ffa3d9a9ebc6c50bb64f2281ec63f20794f562558ac4a7a719343298b8ca7a318dc3178b3aa4c3498433853cf803608cc92253058c5e172c98293cca223444439650a18932428291ed23d20d6466a9e6c5cb11694f2e163836d21192df62ed8b7ca7930c8c36c86faa74b08849d251d98bfa4762812c63120494efe31893bea5e318849784003807a000a8b9c53b22e50f1e02283c69f471b7c7d153bd8d9a4ef256fc6bf15bd3dee2a98f7a8207019c0815221844648823d5c6e30f55473e32091ce8d231854348515d8dca457207bc07501ed21163108844a517192c9455099808242629e3c53f26c54bf60fe92fca46b081c91a521f884e487a905c22324154f162a88f6691d71b544755353843a4d4a222c42508894cde099933685e3086c17851f9843a47e28f9c22323e54c76210931ca6a3085c9a851d183fa4742962c6212589491e3179246a5ff188497f48338db620ca416c6db10592036018880ca74702dc9d153c3825647d2954c41525514f0620f92c69f2b1b347ca4743837e1d0a7d1c3831f463fd2812d02525154e1e1689386a77f444494553bd83b23e54226929aa7634ec45bd53bb855646229dcc7bf276f215439053b59f4e0d229d9c63116ee0aec31c87b716694ec636f8ab4a3df183430991eea75f112c34253ad884e14a2842c21f21094eae33085bea75320bc3d2831a85f704b417d53a7881e02d43a253a5a10218229a9c42126a50bee17d932ea74701f49d0c667013d4e7e3338274a55f134c2ad939f255e14229cfc4d307d54e7636485a0a737199c23451e5884247929ccc63f0d054e5e05d8274a72b189c23753938186112c8f85391802e0f7a9c7c61f0c4e096a9c6c6eb09e93ec61108fb0a717021c3155389818e12729c3c2cf004908460df8210a70b19649b6c63d0c554d963019285828a009284cc12521310c7e164831f21220d223f9c63d0fe6485613e80bb01092b7e2a08adea01f403c3395055a1960b148a3481d8d421a9c38a44e389da1bac27184ea8ef7199439a86a50c550a5e0389214851f0a5c313828e820f161c324881c80ab14fc2a293871412) (ReplayFast.packedGroup 6 0x2e52567c14306fa1ae4567885b0e8e2d342a294cb0e422ec41b5837325122ebea0c81d90d9a334a5a6c85b0e8e297e2a2879094434a2ca3d8a22900b261c510814306fa297c94594a9100928860a1898706fa1ae45108acf83ca2eda52fc6b91443216c3a385452931261e0a18a210726261c2a593630d72297c7b4947e94bf2d34a46872106d60dcc11a82bb249e297a510c98702860df436c86b926c628844248f6b0e5a18647d3854b1ed22b3c164943506a12886a46872106e22bba4c3cbaf06ee28840a18baf0c7a1964242900b239a16243568629130e41a41b3503b83b2522a7dcc655201528860a18baf072618d431e86d902860df435c85450f2240b4424947f1ed63dcca3d835f1faa28825d7cbaf0e520e6c0a14baf9f721b640a1837d0d72538481d82c90cb650a45d7854506e247bc81654e1962a16243484fb98e52050c7dc839aa9bf0b24a6f4fb98db2050c1be86b91f7214dc81d86350f2240b44248b171ed63e9c164837124c53ee632d863d0d2218a47dc54df86e204fc31a90fe900f4f7c4039016a9bb504c46154db81b2042aa6cc63f0d01534e1a494cfa0d61c92a66c4fb07a22b7c3f5880f202e20be88e8b168d3720bc30786150d361c72a44c73f0aa63ffca4454c98c621ae438e89cd10a2213c40787e3289d52a62a98b94a93f1504a6552518c964efa567caef1612150431c855322f50da631e8035005e51920a1d25106d22b541b481430d720b74521854506e6039c390884f1092214c3f08f6b0ee250b456081e51ee62b3c09c949f205150b635c942ca92318c438e436986d249460a19147a00e1aa439e4cd3859a49424e6c585228e1e42410c323058a0dcc8db44b787ea0f221b4d4a9209220841b493630a963c9c669838d139a12dc427914c86d3050c1bb836929524124a64814320ba03cc35c838f29224a22a64c641028608d415d825f29920eda82ec2d5028a0d8a410d4a9209241740a1836906ee162411d86410c56198416b8821054e500253ccbb5150218d42a28323058a0dcc0738a1f94f2432a1b4d4a92092287c0a1837706d14a264b58a7c86d30da482ed3630a9641721b4c14305ae0b0c82592db06d24a22a64c3b3012652ce09881b486d30acc1b45289871e4a24a48c0e71bb551fe36c884f10923ffc7b5947b0e7e28528dcc035005e1162824c6b91502151419182c5229a039c1b98a79a372213a50fd4a90a8a1b6450f43698c7a0da225bc32306e612da1b4c23b0cb643ec14890490b1e162c35681f506d201a4a364a1f943e51ec42d8747229a1e4453c4a1f943e2734a48858506460dcca3f54a985ba050aa48c791143d51ee1c6947aa9170aec9f25445854e531a2e0cf93268e17028bbc4ab22ed4e9e23884409efb3e54744915903b23df400e806f0442522a5dbd2b520522eda944ca7d14f252cc95a525b83ce1ee43d3831aa3b7007c0a4503b8caa162c7e74b938ba21b6440b87e328920c3c37d496d82524eb239fc55322b9079625594c31ee5050e0a181e50d7225b439f838115821b5c4608ad1288a525a39fc73f12da0e0c5cc86b9292e12841c182c90db21ae442787e31062501c4268585064617245da9159150125b693f83810e7f0e2456a41e58e7e0792479c48520751cfe93f88c11632417ca6741e5953a050c1c78b1c82871bd4944873f24fe147ca54927f05921b6437a851f20be1ae4791814309f6533431f82bb06f6195c1b5868114e215140f285c90646496a39fd2890e7e532437a851f0d723c8ca6984fb11e62e645ca896b8a8a532a39fd4c525110c9e99e825c83cb3e1c3a3918b0691050e16486d90d7215141b894971f5e476c428884f109225b44b58b951726129425190770fd21f8c7d386310ba21924a2486710cde524437c834b03c2079419381430e7e4e9aa6bc813213e22d2a6ac2c9293221247d383710695534ea6982c90db21ae42a283711f5e47bc8168b92a94f0dc4a53949691e7531447994d3973253462a28f2186e23eba479c6d90dea531428f858b0d7253442a593631e4223cc27d865327b62852a68c2c90db253142c586b90a8a23cc34886150ca620bc2508a14a98b1ae4a628ad506e2525c36988491ed63e9c396861929020d32a62c6b91f470b241b8949710923e9c84648f38e5a3e8c42d861311e53e8e1b88fa2a5131ae454e854525122c5ca688b1d24fe5312a68d4cb205240b47938b1910b618d42a58747162a45343908a5106d63e540ec844d10554a2654e85450d72417c58e94cb298a3c9c58c92890a95533e3188b090d722c5c2e8907f109a14dc479883ca99b0aec1d986f50a3e32cc79193db09f6285489791411725532637a94c8a997192c81254c98a3e52a2a63c231249d52a6a548ac0a88b214442790770fc6511482f8acea88b1ae42e88649109a16b437c8ac107ca13dca2254c58dea147ca548b08a89f1ae42ed944ea02f1ae480b54c38de20fec936920909e953060f39448905f20bc418885b109e477aa5fc6d3206d52f615d87b6a3bb1ae425091dca977162c3008cdaa69301fc9a454b9858e0bb2a5bc3910e5940161599004a96b4e2c0a44f8b827e0e247c5872ca967176c2c286d30d72217c42e880f0fc6513c41854b18c860c2aa57c545229952b6313825ea957039ca5554978a8a525aa55c84f0fc2131a8efd1df0e39))))) (q (q (q (ReplayFast.packedGroup 6 0x198c2bf94231ecb1194771c41907f92b1e58084a11dc62cac36e8ac69dc7198ca2e8d3688e72c04a3288530e92213c3f085410d7e2c5ca888b0d0942153c77184f9098611cc1e88b27163e1964a84863b16521b5c7b25511885652128d8c54f2361543e04181489ff30aeca5148378c7617d49a090f9106e19fc7fc8712aa1b210c5865343884a4d0aa85cd9b03063922a84c3cb07a210bc58f4f4589b23d12a20c539204e1e443188b1f164e17d48a69440aa0f3ff4a3255038a262ca4580856f0ae2144428a84f727aa2bcc4219503165554164218b2aaa071b4c35c89171232519442788490fc63dac37e86f9064217243448b27256a0df41c883b9056227caa80d3d515e509e610981c304f207c2a7fd1a115354ba60fe92e8a9fb14ac35854fb821204143759230a9f33bac6e284bf1dc153de74b8ea3097e36faa7ac12b01d94abe20292aea9e708ec70a443d887a19baa78c5c929df4fa48558790864f196c11882ab064d43d687a825e864f0c9c14954ed8c7a5392a5dc5892975525e35f9496a30b1b0c8c2542182be5082a50c48920e1040e02f8102a88b0deca2251af8d8646baa46c6db2941519635f948ca41718f4a3242738d8609ca178c427241507060e082f0a0ab1b0482a40fd808a03f2988c02b2621538e19a94e2a3db0a9c8f654eb8b9a2f2292dc2c924b64332a74c69d0ea9539e2498456a9cb124c34254e3843a0c02a70c6a11589537e34e8734a9ab195c9f747b586e21ed2542c5d10b9a2a12a66c1ad0ad953160a98d30a95321247d394a786e242321a8c38106a151eea3d8790a9131ae4a4454998bca168aa3dc5cd28f544a62558f6924da15bc894548b86e20e044c3548986e2525c4248fa7211b0b241c0908ca8ff0dfc4e94f658a02213c42987e30e9208947b28566a8f74114112546f8f2249ec9ef50cd85924332a31c229069146ee37891ba87bb0f0c1ee544f8c9619baa1ac58b0cc23f3a929d1190acd477e41e883b0e8e3dac8ef524fa2b2494c927542d9f0e4f2a5dbc321066a0cdc5db53c9857618fc86951cd86e247329b1c6bb279149a635b9268a51312242bf83bb21a61a1c894921f8446487a935c6b70c6e165a91dc1b11f95475631f91d485d30ba45bb51d5857609649c791d4a3db08c412d51d584b647b49f7503b892640ea8e6c6d90d6a1cfa8ddc3fb09e923ce32c88f2a34f3e9c9e5473f85920e0c8f7871f0e7e20ba8bbcdd51b7e053c0b28daf23e233da87bc383294d43d699e8292a09301bc0368342a07718f48024243848609343154ff582b234427e8c39b076d3de611894250c7e196c80290b504b643ec7bc4bb7976e1bea7d1c39b07653de610e90a09e43124c343478b8b0e1e2c45a4bb78b9242843434b9985660e6a5c8c38f2911186e320861b00492c568ae8ba0959f08d49354acd8de213ba50ac79d10411e8e41087a12299186e1eb845082870ba40a187a306d60df435c861b072e0e544ee8a9d04521514510813f0c620d3456887b906f6195c3f08a4320a2039ca168ac08c370ba40a187a306d60df435c8ad50da60ddc54e8a151582128430d82c706f6290a3d1c2e902861e8c1ca8a9d072e2774114837d0d7229e61b89497027e3f423d1c2e915aa1b4c0a1837d0d7229e41c989dd0ca61cb442d87470a8a453438e8791148618c456682350f462b4253cc2e90dea2a7450a851f158213ec1b88f109443151487a4a1585d22a740a1837d2989264619191a6921f152c296490b8fc61ae42c2890e905f47bc888473f909218647d38ff48637038c18042e985d21cfc0a186b90dea20bc1ca8393144e151418d8bbf209218c436682cd06ea1c74428907729822eec402851f17324fb427d80ff1c850c6e0a1882f072a1cfc17486d906fa0c6c4858b9901fe26445408323058a46ec410499186ea40ea3d1c2bb249d0c6e39f8143072a0e4c51386d906fa189c32a8bbb03ce26445408323058a20843d1831a93231b3416683751ef1242e174863b0956050c41782e90b1243da417c14306fa1ae448583971322285435c89ef16321514a4c885120ee53044174a15827e1514a6a48218d7220824c8c90b05d2162432b946f0e6a152c83d490b8e7e050c1be86b91f462c72174c9910e7e050c1748395176a151431f8bbf0f22214440794370c8a2d42174c99105d20b6431f890a93231cfc0a186b913220ba41ca8a7885d3285448580e7058a0c8c35c854506e60ba43ce884f293128560a186b914420e5c36c837d0cae41442a28a15159e2c547908b90959f151431a90f50c6a16142a28a511612128482a4a158a8a27bc7908a1493231ae40a1873f05b22644485839507260dd45138bb5177e176c2a2864d0f2240444288299101e4fa411a923a9217050c51083971215243ea27883092171ae45db883d02860df42a28acf10a2203c485813f29a9242e36c86b91216243c58a89ef1632176c923864d2992404437c93e9079e0b2c14d829d1f5f141484949918e7e050c7d783951326264432c906928313ebe510865720a215140a1839706fa1ae48bb8371027e3ebc5c891d5142945de58a8b09299a52f45774bb78e8e2b3e2a2949728c5288639f814306fa1ae458e94df1769261e09f90fe900b162c8bb473f8286261c40283930db2050c1be8a2110ba3ffc567814306fa1ae42a294cb0e7e) (ReplayFast.packedGroup 6 0xbfc0d488491ed61b4c3ff8a9f06fa24dc16e89f0953f1b4c39692b50c8e28ac49cc48927dd24de36682ff16511ffe366865315b240cc396837d05ba2a7a0d4d46503521b343598b0b05ba50643ff8939126e151438e862d0c6241a432a8b548fff1b3417c8b0b03521acc34f900b27aa19542a2871d0c622e745c8809885ff453c17c86d303521b3435986a105fe0df45628b0d0c7215048bd855322521ffa17fc6cd03521a8458082f905fe0c84a0387ff0d661b4c37e84f724d90bfe36682ff16560acc1bd83b285ff0be43668b0b10923dac17f4b0b8d9a1a84a328ac516192c0617c86cd107a20ec3a38f6b28ca2c3481d8b2b05ff0bfc95a42f98352447417c4ac38836087430549a38c62409a3ffcb0b29122b0a17cc1a90d9a2c0417c81430a7214048a781ad162a15a44d187fe962b1a8434e854f1742197c93e49a38fbe2b740f28b1485f31a8456281a90cbe1a8c3668b0106ea3fac5ac90410c721acc0d48545223221443f4914f145e2edc4d189a10d961a7483482f90c7e11c45e491230c9a19cc14c91eb04b10be63668b011fd6453c93a82f8a24708440ea93f085f31b345808feb028a1acc0d483750a8a446442787e3229e268434e912305f208440ea83bb0b8a16cc0d9923aa4eb4e5c23551238d462c048208add0db21acc350869d04b2025403680bf020a0eec19094070dfa49d45d05119a8ca2d6438e862d0c622f2432a82bb29c93fae366941916012ede3668bb705ba2c925dbc6cd068a2c0258fc54927d614ca56cc65304520e1c1b88feb292d2ab601e803b2919071e014802d099906a65db81c70ca61b4c58f837d0e5a216c3a3946503521b34359869f22322ab42a2871d0c6208d49c28ad8a2332edc0e386530da62c7c1be872d10b61d1ca32885f20ee1b3493d94c122322d545c89123173949ee5a98b911736448e9ea9075a0ea050a88cc1a90d3e40f281cc6590d012ede0d48a17038e1b34359869f178a2b740f38545164e40f45e44b1f85ba06a256bc3f509e906a650b81c70d9a06a45e28b1f0da6194c1c389ff0e5906a650b81c70d9a1acc5db8b2515ae050c29c850116fa44640d49038a2331b3488c4ad7942e1b345db8b2515ae071c88c86cd0d661a84891912b8a6e14b2891cf27205a152431c8af0976f1b345db8a1716012ede0e38387176d44661c68a9e95af285c3668b0115ae050c1be81c70d9a1b4c329872d10b61d1c89e90270c62525c81ccaf1297a2c8256bc37d142e1b343508ad7164a078c814885b0e8e51945628af095af1b34a448ad7142e1b34580837d176f27fc8144a178d3a230a4efc37506c5159e8229464838f1b340e38567145e1b344ef948913e222261ca83752255159e2b381c70d9a2edc34e90388acf1b340e3914f072e2c020e3c1c70d9a159c444914f0d661a7c58f8545205a18c431c8b210d222bc2444c88913ff216c3a3949691131b4c359872d0c3229e22b3c1c7229e1b3417fc389071e2a7a0e3c56702861b3451486a10d9a222444386b30d3a2b144ff86390a825194816885106fa41dc88c84f709f6285c27784eb07ca523441681dd0ba228ac35184890cb211ac7b983f50106035c0a48025254208fc17f81c6a2331a8456289ff28ca213c3f1885120ee15043598639205a1b4c5be86fd1456122432c846507ca523418789de965352244ef45678d9a2ca42b38a2f20eb15445c3c1ad1231159e5948567170d406e7fe91e68acf1acc29c850116fa1b543668bb70c9e154439591190ace217442d84710fc61d1c112871d0b9218b48a78b2b0cb60acc3414bb7a29e2c025c3c6cd170d2ca63668b2914522e1e56b9489229e078a594c6b30a7214045be86cd0d3a2ca25bec6d50c6217449404b299f6e2ca2595cb2129122b62594c9df1456522485f839513e12c9e318944924f61c7258bd3eb0a952c36578948915592c0656e948916492b1e5bf8b8b0b9a2e12550cb7d170d294e350852c93e701d403986050e31245e2b98571252111ce3648472906f0aec2fa868688e7195c373883683c7025c58b81e30a9e154423941e383c62cac04b8b171602210c4618b0d0dce41d20f1c9171602025c58b8919165251044248f6b03c5246629c86bf0a021b4c8914917812e06b458b473b8cc6119204bc09715e61cec58689171656154c580854920c9245e04b8af326fe2b1239dc0972a0111cea868b2a812f025c239950489b7020c80c447388e6025c580946510a221247b5901b1ed23dcca8184ab109e1f8c3ce880f0d7e245c48c81e309b651642778b290d3a1aa43688aa1071e40cc41092b513e6294c593848929420acc2bf809b0d0e2edc0d893c300f2087418344db8856508c1ed8b01122e246406b92ef0292020ca508b2726f2062c0d094f7256a06cc5948fb50e3217241398b1f036217ec99841e39ece2a8204bcb0d08e62c04a3288491ed6025c0f18b2b29ba230c7a086a7165214b455085d509f603fc721856f1c79078e2a986dd206e2c9c2448f50812f11cc5868b0128ca21247b58917123211c404b84f709f62ca49488f41164e2cac0d1c64b0aa61b74395409788e211cc5808b0d0942519442487751ed6213c7ff87e108562b7c21a8ac7012e2cac2a986dd0e56136c32381e2812f5374331873b027211ac1be809703462a82563cb0d03562b1c2a98b2b29ba)) (q (ReplayFast.packedGroup 6 0x14d4a6185370f2221247b587ff13b228341c7902c812f20641ad81a90c6a1acc350914f15322b144f08aeb012e151c8164a9995fa473455a4097a29e10cc1ad809713c244a42a98afa93c30d6c0d486350da61acc350852d0a6a14dc09c879106e221248888fa72949025e55c91cd012d20668a78389071e2a62395c5e3040e4fa213cc63d0d3e1a7432a881926da09e434144df8a02050a219c35b086606a435984df0c6a1b4c2e6906310be217442d880f0fc61d1c306d45b0f21137e1ad81a90c6a10cc36986b309be15148bd44df83521a84306884f09bd183621981a9169a1f8c219835b0da62c5430681430d3a1cac323865313c244041c782ff1536453c4ed49e1812e453c1c789e0964718fc83444eb8d421a742754b1586e20d6c3698b23035110ce0d4835b0da610cc1b88b2288670d6c0d48b1508662ca458144338c6a52fc32585db10be216c40787e90e8e491c3378791079610cc238853726f62baa594cb150c1a4f2457e4b23a1ce21247b583890e5d2c5656c8b148d23192c3298a0e8c1b14fc3068691162b0d6c36981a90d6618d48bd8391071e453c4ec4691970e0d6a306c60d1ece216c3a38691035118360d4860d10b61d1c348c53f0f2118361ad86d320c61cac397860d0c8e0e241ad869d15321a4442790268d23078c3f19101044a1724a7f435b8d220d6c7bb835b0d221544348835b035214fc3c888491ed61b2c7b38aa50d961a441ad853f03521e444248f6b1ece46648a789e4935315448cc47319ffa1cc21adcb1510923e9c1ad89a90d961a7c32c8b23245a402c51d8b3106e243345744b2386b6196458a88510fb2203c4d486cb0d222e3c29c81a90c6a2d941e891af04e607242e482bb06f64e6441584710116110258ac9a90d961a445c781a9157b18d4813434d870a0d32348c6cb13521a4458a8bc08d9b1524228469196521a441ad84930d960aec1bd93ef0d0e1b3432a93530a924dea348c6cb06b62ca455e869f0d222c8a594c1a90c6a0d6c36586b3162a2de45a7854107a20dec15d8b290f6a1c942e48851101e1f648d781c910564e3c04593a727312ca63658b15157a0dc458d914f164728948198ad2962b4f241ad4b0d8576434a585c9e5070627da56dc0c123e12af642d874703522b643c849ad846a26b255bc7310e5e186483649ad8c7e50641bc9244935353a41ad490f8c0e1a1a366c63f271e1a12291c6a10d3a4fd4275435b8d9a1b2c1ad8b8b0c96148c55e81a90d421cb43e1c85b0bbf1d1c26f45dd86e204fc888869521fd148e36686cb06b60e241c88ab714210d6e366835b0aa6148a2d3c38315a5148e2ee86cd0b4e192c0d486a10a4614b429b879110a21fa483b880f158a10ac31a86cb0d662e5c0f28bb90b9640442ca866f105a02d49a287c326591776366855106b5169e1ad86a10a462b1436686cb0aa22ef2291c5230aaa2a7a291c6a1121e1b342d38adb0c96133c0d486350d961acc350852d225214dc3c88851109e212440787d90fc23dac291872d205a1a4c5ae89ad13520f4413984c30996177c2ee811b20ae11d404784408a4706a4350852d0a6e1e44428880f0b4e44a456d84cf0d9a1b2c1be82dd1616172c13983890a452c2e0f1838315c12b6e0d486350d9a1b2c3598b61225215045e6902d15b60e4451b4adb95ca0e0c8a78b2c8b4f0d6c36686cb0b4e154c5d445a78d9a1b2c35985a70a822b6c5648b01871e532a56dc6cd0aa60d6a2d3c35b0d9a1b2c2a98b4886b706a452f86cd06b6192c36588491ed61cac36f86dd15921b341ad864b10923dac39586df0e620df483186cb0d461a741c485a706ea41048a7905d06c24a8457088f10c4e50122d3c6cb1549148e58893d515ed137e29685370f210d6e1ad852310a2203c0d486cb10923daca708b6104e6172456c86cd20c62f344278fff0d661a74894865f1752169c36e84a107ca1cbc4e684df062e2b9256cc6a12255148e52f81a886b71b2c5de86cd0e5206a431a902710923dac831835b109e3ffc29c81e517521b7489291270a45285e32587308d9b285c3664ab7a29e2c1254fc6a1121d1b363658a9f16622e3c5e981a90a8a1e44428885320ee1d243668bc1035a46c45d6914f14762ba49e681e517a11b363508ac50d962e3c0d48b6507a22f4c36686a10d3a5194428880f04e617242e58bd10cbe169c8d092a9175a14d457485d501fe38da54fc3710d962a7c5e94a21870a288254fc6cb171e151436586b3035218bc39288491f4e22268468ae88f6b150413990ab0e491cfe1fb929e8a7b3e1c3a3918b069906a636586cd03522b6c36581a90d9a14f459182c917021acc39f8bcb0dbe43da39fc6cd03521b2c34e873f1f6e28b239fc6cb03521b3429e8b2304520dfc5c086b314f114f636681a90d9614f474c8bca8a7b06a436686cb229e28b41c58b810d661a7c4b5903d178d0be636f873e835306a436687b517062adc17c8a0b2066216c3a391cd15fe1acc34f888916fe196454f8b730a7a402c59b4a9f8d9a06a444493c916fd22260d486cd0f6a2e0c55b82f914160e3435986a12256532a3dac88903521b3417c8a0b15fe08a455b94e916fe18c435987b4926f196c9b642f98d9a06a455b82f90d3a3eda17ccb83239a453c57f41a985f206a483a47ff8ca652da17fc6b30d42444a0d4c6cd05f2) (ReplayFast.packedGroup 6 0xa7c33a432d8352001404b863504f21acc1ad8b8d14a614dc3c88851101e16541e68967109e1f8c0e6864917120bfc5b886d70df61cac4b184eb0ea21ecc3a7875b27a6284c21a81a906b6001404b85370f222144407884f0fc609e435986d70df61cac27588530ee20b64350914f065a2c1c16489cd094e14d4074813906e205e20e6c005012e06a41ad86350fd209e4359880f0b2a0f34935907712ce258c2c282d90ce219bc05a8205085a1ff40e6877f0f021f2c3a784eb16e24d1417f9439171113ae36b84ff0df110ce3a383cf8a8e13ca17fc005012e0d6c17f86d9157d0d3e15d868686374aa41f083e3003a01c4243809f08cd06f631f93ba812f06a452f84eb06b606f436c85b106b606f436c86950b5e025c0d482790d66213c3f1884d10923e9c1e786190c9a177c18d836b08661b2c00286a11ee6079409c8a35069e275a219c0051595073610281bb03990f3e1ad81bd0db21a4c13c884f0fc61f8442887e9101e00140d482d90d662b6428288f90c6a19c433780b527d208142ca83cf00561fcc85787dd08f6140421987008a0b1414a298700886718d4338866f016a4fa4102883b0b2906f604b81a90c6a09e43598851101e16541e793e906b6213c3f187e9000a0b64a2d86f90df612d439589cd037a183421990110df2141426f884d10324f544c0483ba6b61ec450348198cde02d40159092886718342d7884f0fc610cc40c460d86b6213c3f186b304f21be426f8097109a13ac002860c88670d6ca448279109a0014326883b05fe10cc8a78a1c9077078c8a78a34903309e435985af06b6213c3f186f909be025c42685df800a2b2c8ba8ae28b63001457345af812e06a413c835b109e1f8c42684eb000a16c40a185af0c9218322d7c6b303520d6c42787e304f2214440786350daa516c2ca86f9096a273428285b1028623ac04b83cf109a1fa483b84eb000a16bc18685df0cde18369ea8baa8bbf0d6c36a827910a241dc2d7884f0fc61acc0d4880f11d61cac9f4800505b24c4405a901115cd025e0d4863504f21acc428880f0b2a0f3c9f4884f0fc61fa483b87f309d600141ad82d916c6025c5af86d50c92215c47586f9121619c4337830d03fa141405a931089d709e40d487f3035218d440c8279000a0d6c359809716be1b5427588091076212430645b18daa14e4a3d44eb8fde0d6c0028819012e2d7c36a81a90c6a09e435986a10bbe2d2c2a2879110a2213c40787e30b2a23ac37c84f7096a13ac4e683e50b620c3455845df909a177c41e4883827e0d3a40cc35b128e0f2c44784df028606a4441863d04f21acc31a831b0a72409c4298749103211c4a66494784f20d6c0d486b3128e050c31a8ccf204d251e44186270c7a124c2a48457048a53b240cc4511032115218dc4df028618d4813853910a2213c40787e10fc64fa4112870103921a4c190831b098d223e31e84930d99220e34f93849033189c31e824f275d1fce40c82728bc7213ca32427986b606a42ed80050bc609e45b185cd179e2e342e48ab923422eaa2f1c27903520d6c2e680050bc62d7c5c493c909be2834a428ba68f0741a416e45e38caa1724261c63f217509e63508ac503520d6c2e6800504f22eec0d6835b0352176c00285cd04f22f3c5c486350b92130c5dd84df0a72409c42987490ada11c431e869f0cb21fcc34144c386b606a42ed80050b9a09e45e7863d17121acc9ea84930a922e9c22884fb09420f2c2a284c30fc2524a2f0cae729122cba13cc35b0352176c0028279171a2b9ca448b2f0873191411a8fd484f31724242827888672c4ca448aca812f00142198b3f06b6025c57c9489156110ce32e94de85975224555409795b250648a78005012e281416e8b3f06b606a43598ab10db2250c4a2894712920b642198b630bb6193480894c90f220a7414d82cb10a2213c40787e3248e4fa493483cf1f5d10ce32a8b22812f0e5482f400586b61a8421980970aa2050c5628883000a10e41c4838f229e2a5a21cc00511060d6c0d4863508661a8404b855102862b1436986b3087214b429b8791205a21247b5872d0c3229e48a78af288730014441835b08661a8404b855102862b142a986d303521b2c359896d0a8a1e444248f6b0e5a186453c914f15d900161ad81a90c6a025c21985510da60b6435983d10a8251944f08851109e212440787d90fc21f8c7b58273235e17842f1802b111e28043968617087e10e4057847f215a1f74002878303992806350835b012e10cc0d4946510a2203c80b88830aa61b2c1c4838f13af453c57d81e2911f141437e81190999220e1ad81a90c6a10cc35080970aa2050c56285530da61b2c359852d0a6e1e444248f6b0ffe220c4fe896d140240b41c789d691070d6c36981a908661a8429685370f2221247b587ff109e1f8442887d9101e025c2a881430a6a18d456285530d961acc1e889e104e646bc80b85c90bc2178c0158b151106223c21c86170e5a0df41c482dd2879223e85680a1011e02a48f8827519cd220e441896d111d2c5628280e509992bee54d896da34249b4894896d23752b7e1b590e6957313ec506c3d128ca442456f4a078e560cb24f0d437103342aca3247c3871a532a04bc4330aa20d6c04b84330da606a435085531032281c3e187fe90330d6c0d48635012e1b4c35986a10a5a))) (q (q (ReplayFast.packedGroup 6 0x213c3f08851101e1afc31c83d10f6a46bc88584cd0412104c0e584a3094a047c42c4a37854e0972503c7c9165e3da45034a258c8a3f8a503c553161d28062a88b188f9314143e48b190a9e210c58747c98a0a198c581911d1e82537446187c903c625b4500869d158a0264a118af51fe227d44038b2127f64fcc243846494034dfc5818ac515ea3fc488e8f4113ea02640f1896d100e190c59049e19432079c5d149dfa026001435884b124e20092174c09905d225b24ebc4d309ae39224dbc04526b126d631191b8935b41241d8498d859a277a4b6c9d7136a26b45968ae5072628dc5e9896d131926d65e989cd136a28dc1c88f28936b26b459689b5136e3e645c5914f15224b6c0738dec93af26b42828b2c92db25b429d8b8a939b26b4596896d0aa2153c5e99031175126b64d68bd31eee25b24d6c9ad146e3f9c4d68397146d26b642189ad0f721e9c5d488c30dda2b945e681e712cd26b65728813027253724b6c96d012d09c632882708f0b194c3c2498fa322432a4c6d03310b61d1c3c8914d178e13ac548496d92da15245b08639229214dc4c68b2d06e21c944248fa7211a2b924c6c98d0a0a2f4a4c6c96d0a922634572914917162d8429b89b7136a08d41bb94170272263c54884ff06e6177c07382c5109e214c6e78dd30f3a1dc41c982ed02f205d40e4808b031609649cb8d3e931f25b44da89b70a922d845c5872915ca45841bb94170a56410c31c8005229e334c51b81c903a207649b28bc7230a20247b5919d0aa60c6c25b8ba8931b0df499c898d17a526061c4813f130114f642d868f0a7925b69c18bd312da41945c5498d871e2b924c0c3711f0925b62a98f691751259e1c09144928f057c68d4241813e09d4120485782fa362241dc66308dd20be20b83fc8b670e5c2d94695872e420a23ac2c70d82534a220c6dd0aa61cca18fc0ff063d025e04b8b1b06e220bc23a8b4f0a8e1c8c4248fa7088111d623a8695144a51ac1cb86a50e791a5604b8b1b06e204fc1a687bf10aa1a52417c6390c622d3ca5e8bbc903341aca4b47c98d4e1cd23e2c6e324b51846424872288834234569434d84520d3221dc4410c2210ea3c1c58b0b12181a2d3d465215646ba23acbc1012e2c6c2d384751782193c5dc858b0ca628943c193db177911d65e0869510923dac23a872c8f0b41bc3c2868f1f111e16396868b20dd1e0e5e08ad30c96025c58d83830dbe1cb442d87470d291cae1c1928a8e0318c438f46cb8dbe498a34ac0971636525c5bc427186fe43340f390c304e116ce11885b28ccb088c1a14633800a4932306c6c7221d13fe07992db237d025e04b8a7f06e62b4c36084ff177a18cc928860c8c670e3c306c505178113fe27f8bb30b1240f22efc5470c72432a2d9c66520f913fe1bb84fe8b633dac80444ff95a614145e0838f012e29fc362898f131a16bc0a2814720260dcc92884fe8b5f08d4a0a4505872a451a27fd03d177913ae1bc8bae812f0b7404b8bbd0c6213ac5a7864506fa50641bc8235131e26340a381452026402c8a783950c8e28945698bc12516217c83b87e9249e2ecc9e68fd5177113ae2a38097177a18cc16e837d06f208d48a78395144a2b4c5e08653299640cc35e885f17661fa492744a980fe009204bc659131e18fc4c68096865b0de419644758dbe2b4a219d1ef105e4f7438f442d89be2f0427c8bac87a700140198031060d0f3600282cd29064a1a17dc00506060bec184435b8b8a2b0c2d9432d800a0b34a41809684f303fc8d4422d9d2a07da0e6d489013106a62e687f2800b1a74461800482830d7c7cf40978f065062002c097000a2afc0d48005012e18d413c86b30d420d6c0e68b3f065a0f348738851101e16549f488491f4e213c3f1858505b21b6437d86f90e56102c2168a13229e40ec5838b7b059210f441883c107a61f243e28785045a3dc40a084a8885b0d6c0d48005012e1a8413c81cd167e0cb41e690e710a221247d390770d3e43349ef8b071f722e221e6c96912ca0dac1b88b07229e0b7415d8a13157e4f940e493e910121f043f7884f27be1e445c4853f0caa2c7c5bd432d812e00140e68b3f06b62e341968371160e453c322823514262afc2168827102e53041e6442d812e00141968371160e2afc8a78a1327a608d40e68b3f0c8a0dac5c681a90c6a09e435986710532096c0e49305079b3f545c4432d835209e4002809721ce214440793e9039218d44248fa70fd2073459f869f157e0cb4509914f211a2c1a196cb8d27a643343388b0706f6402c14c938e839b1acc0e6843310790bfe2448576839b0d6c13c81a908ea2144407926b039221247d38097000a1acc17f8b710dae1bec19081cd08562afc07f832d211a2c1c1ba8e2b25460c02196c37106590bfe21685550352001404b863504f20d6c16c86b3099e0bfc5c486d511d61be409085470f2221444078595079a14243fd87b3140e13aca378a1289d706a400280970c6a1acc8a78b070592522a253c371130d11d635983ce887b1b5c7d2442d88562a7a196c9ad160d07360028097171a06a431a827914a614dc3c888510fb21fa40e684750cea02b421e41cd83520d6c0028097171a294c29b879110a2203c42787e304f21acc31a87e9039a19245c482ff16e21b5c37d872b09d64f4c2ca83cd12ce258c3a88799065a) (ReplayFast.packedGroup 6 0x162c2c7822303ea41f25ddc5890b1610949704a27979a1c3c2c5858f044607d42c48c0d06720d045138c01084a3a145dd8bd318ae32ca5e9c89d17a5315e2c4858b084a3a1433e8c4b84d2325a5ddc58b0b1e088c0fa8c86944f1ab42c58bbb144e2b540f38c8106fe401c58e4c0d979a18a4310833907460e74966825a98032f3419c92cd0e1e18a431092c307560ebc12d4bd3913e4b149464bcd8b161624300822315b218949f74bc795622cfc5b2948915f12ea65d48bc382be05346004bc184462b625dec2210f052ee6312862121152ede31a87b497674b2460c4baf842e07ca5d4d0dd18052e9e103820b18d12e862c5858f17412e8e3e583ea97430afc15981f2972f31bc64d82e518192e2e31286210d012e1e10580b105452e062c5858d09ce0ff25bccb890b9a2e3a5b0cc5718952d6e2c4858b16b52d7e10e8273084e45aa5aec64d0c9228d25adca890b962a3a5accca7195215542c08c530a6e02cc08f872520ae213c26893d6969f301c25f8c8c969b31e465082e518312cb610b822a965716242c5807100de1812594c58b1652176c2e58bd0965316242c593ff17952c8e3368c96963f1734a5d4b1b8b16162430086a50d3e0eec58ac715084e38ea57dc0d726052bce213860495232a4404b4ae5a7f22e3256cc4250f052b4e54a80e7171d2ae6002948322092a7e212857e9523050c5bd415b952239440ad8d10952305440b38d0294a7294c6df816719ed294e0b18a5294ff108c8434a5382da3442503c77102e9278630f846a939b2fc460c815f18c9262e26f86fc931318e435a85d124f213ca488c5fd0bfe01e2484c61f08dd240e01f80451312244448189078906119a481c9891222011401f890308ce15bc4c58989122200fc02284670ade01140208f69120e24242a08f451c8d26fe35a8b7c9317151c7ae49898aaa017c022804100c6262425584f50dd614a24c4c555100f017c03185208f9334bc73781531bc51e8e2e581e28cbb1974376944c894b1064211846486370dcc38042e986e645343d082ec84e700cc99d41a98c86074c9e7414183521f240a0831b04e60ba2251c041008a13d21fbcf810e3109ce9ea8099071e09cc7b4853709460fdc4b687a3225212923d1cb3b0f462982252d1690c7213cc816884f170a285454543f7895614d40a381450dd65164020810500ce404c1fb86b0894712ac29a8147028a3da429b82cd100a128c37594592472010408280672025128e1c793d52292128c5ad902d0c6a2d541bc8f7c89470e3c31c84f3205a21247b59033229e28c2139c099000a1acc1c793d504e629ac53085450c7244a48168a8a84e71acc1c793d504e62cec89486390a8e40b45c24273871e1514139912909461e8c4b644a3a7aa2d6c35986c91f5a2d52139c373058a1acc34e85df10a2213c40790770f3a20848db89cd0642144c364927307ca4724139882d22522f0a1fbc2d31f3a2162174c1410aa226244c58f731ed205140a3853720260ba453e837316ee03cc0a180e7139a1bac0f2923701320e3c1fb923906ba0d5c6e743f781320b141b986c11316262435185230d920f941fa8bb1004a18d411f90cb10a2213c83b879d291a0bb40ee944a85d312ac0028aa30dd60ba218dc7c90352050418d85530aa22e5218dc7c9035205042a981a90f92128c0a28b6d0a8a0c6c1fb80f314e6039c1b98dd106aa375c0cf818d1b4e4a0c6dd43f78f9206a40a0831b0a5a1a9c35784a3028a201c252814706ea277a18dc7c9035205042518147028a15242958b470c7202642ea838f137e00145a38b6d100e12941ba914f19a607240ec81d1173a0c6c01291af079220241f283f70fde2e8c4f0948c937f2db42a2813901e629cc86580e706e6214c3b88175030e368c1aa8da48947128c0a048078aa625e2252c55312f5128e2a9897912f6128a0a0c9bf13760504251c377282d05060a08bab0a9e128c5498b8d25b6039c1b980990baa03fc1bb8da2894726ec4df800506ea0b348a79417028a334c2518f8f067247d491183bb00ea04bc870916503b238ea251cbbf137e26ec002941719a6051482182cd13be07640e886a70de6009456283f706360f220a0c9bb137e3dcc7b48145028e14dc04c81e5179e128c1b58373100e2a4c0a0835d0726277c51c86eb12da51bc5e48643277a492a251c4a5177e3dcc09c8f690a6e06b450381e5179e02645c686bf09460dd48a78cd3147208440f38eca940f2efc7b98099035a3da429b8139171a001454983730d66039c0ba876f0ee61e7442a88210e4a2734500c6350d922f22252d3d516c612945c68099000a2a4c2ef884f0f3a214440783730d660b1441091b7139a0c8428987190d9217241398bc890b31aa49fb480786e60b7454944a5a7aa2d8c04c8b8d0d7e129454983730bbe0b14427879d104246dc4e683210dd64962252cb8d27aa2d8c4dd89bf06ea0b348bc914f282e20144b68a3919a62f3c40381d91791128e54980e702ea1dcc9db420987a2442a0d4c7c9165e28043e48b2f140e14dc2a48af51606154c58791291ee6078c09c9423041244c48bc8e8912da06a4590420996061afc57a86390e4a214c3b8820914aa039c0ba818d2059082657a863916061afc3928851101e154c587917912da405c7448b20811b039c2ef88530ee205e4046808f02ea)) (q (ReplayFast.packedGroup 6 0x1b0446491390f7e21545c18725136318c431a8bc891931aac356813916b2038244fc1e10d4a1a7c5c5871329751ebe3128629052209fc65847958eba173a193c5cf019607843ca82d9064e1d74a5d43278c4a188434094ed259a09fc193479585b21a9431286290c421a7c38a8713238a4b3413f8a37172e0a4c1d0910726791d760f086a50c421a7c2e490b50e262f4a2e7c0cb06d61b142c48a2f0d7a18d41bd837713a627e482693ca8903469c42443ff8626308a13fc58b0b1e03ae10b81f481971b144d880eb1946032c356862906ce078464c827f06461a942c5858f0d3e0b5c0fc8a3b0e2a31fc90489b284ff078413f86ad05ae274a13fc6ad1932162c34f8303060a3efc5bc40cb83c21ab434f827f184e032c97783048197120413f8c2713a6227c64580cb0162314c0928ffb2379032e0f08c990902274c13f8c27113e322c1058a5901961e5414f40cb83c232644e9889f1916082c9778c0b0232232446285890f5e1d742e790af066632ac1ff86f529121e0c07480730196041244fc589151207841d382b31636303454945cf918a2a242e790ae84ff12040f08c990d5a16242c5858f0d3e00e4189811318fe07d40fc828b04fe3efc0fd821717ee322c1818cab014e23145448b5b0b9e0a82240c1e10b16163c16c848118fe07d40fc828b1f7e01cc5fb8c6b25da309c0c780ed188512060f08c9905b216242c78313184e120408280730246076c602448185b2078464c85890b16163c2c680cf01ae301496681db195601dc2d58ca51ee60ff2075c0eb0d8a1ab424082d70d070dcc1b88a5889030dcc4e940eb93621b140f086ad0d3e0c0c44f80ea87a7308461a85ab185103ae2c5869f03c21ab41818fbf03920c141e986250c5218842c7858d03aa2a3c12f92f106ce2d741498c6f00fa02dc01280eb266612043414bcf987a306c1898c408d0718942c4862106e22c945838545179e2cbca788682979f162459285cb29dd2d761b889f8951f16242c58299054e0aec5178a3918d218d45ae8a8e913f162c7df86250c5200fc44f82a705252f1664f8c4c951f49249f449b18b161b1451a8a8f13612de69778bc493670c4c61349b18b16078464c86ad136226cc31286290b1218842c7858d0d3e0a9c12d825f1f7e31fc149831300fa309c01292ef01ae0c140ed807316b33dcc0844a8f8b161ab416b87a386e2078a362c58b0b1e09940fc8c870f461b140f383770b1609945ac81e10c521ab41dd83670cf62a3c645826b17ed2a3e0f086ad0b161a7c1b98a8f0606075497847a38d8a09940f086a50c521ab42c5869f0f462d640f38b79073e0e9c1b38be3179e31c438982bb16352f8e64c8c5102c22f8c63b8c08979f162c356862906ce078434f831306462a3c72092ef18ee309c60e816517b11e8e2c5858f16511b163d1858b0b1e09940fc86c5190d2f16613831318fd2de635690068f471e8c164858b0b122de41b594630f761efc83b8855116a439c5e24b7983c20d141328fa30d3e1a940f08b790e261c54213858b0b120aec71d4b798b162de41328c71291230025bcc58b0b1e0994594c1f9190d1e8e2c5858f04ca07e464386a50d3e07842e4871304ca162c638948916f11b160f181e713f107860f08cdb18da078431286290c421e8c59486c518da0c8431486ad0b160a641d1836105762f3c5738b2f0dc619441bf87a896531b146368c57026a078431286ad0c421a7c594821f18e60ce4a418bd30cfe42d41608423113e01e2639c21f18ae04d41a18c73054e28e2639c62118ae0784312867f216a0b0402d8423113e3ed2594c62118da078431286290f4716242c7868117a60cfc19c93068d8b2ca419c8b5b0b1e162419f81db18da18a4356858b0d8a0e8c1b08c7306de1e8c5924c73995a31b60f08cdb176e31b41ce83a903c22ee46348c4b990e312c6594c698b12162c51a8a390b9628ba62bc1e10d4a1a7c3888c6918ad31c65e88ae903ce28ea637c6250c52188415390f498db189431483a9073a0a42634c1e10c42189485d4c5797a6336a606c5cb19552f365e68c5897a72ca42c4858b12da53ac5e74bcd989a16ac6314bbb8c6a1af49b88790976f162c2c792a4970714fc2a28b7a96f316242c58b7917052d6647d89b303ce227a5a7c2f51825289e66d8cb90b2631e24dec6c3176d11a65a78c9283c3162c0f08bcd0e1e16242348e85084a289c1d5857e83c307845e68339259a1b16314862104b5078623480611656088c95d9059179a0ce49668c710b12162c74290a3084a0ffc513870f0dea163c0fa85c90c521ab41d183af07520d8436281e1190231fc15381fd06e60c56a3f8a5883fb29241b78aa683c31ab431483610b12162c01d81e115ba2b8c5248aa70c5e1af4163836f18da32940fe8b5883c316242c589bd178a2a240f086310d820c524dec6bd0c5e26f40f08314937b1ab431483610b162a3c0f1836f19460a9c1bf8a34862b00ec2c085370c921b8c18a85ad197632f46398c59102a047c059874721964ba218ac1e70d5a18a41b08315054e27e41b789d2862b00ec651831516b11b162c4858b179e26f45e48ae7152644ec59786c506de18d463f8ca503c22d62234cbcd0c422f4c5dd846906820b048ec44698c4a00fc022846898032e240f38abe97a7289c31090d2944f30343128a270c52) (q (ReplayFast.packedGroup 6 0x30dc1898c8683f304f41d381f88a13164c5f844b9886e02843d784598372319221bcbf1015a028c05781b9113e0f2c310858b097214242c98575085215bc60e8bf3189e316462e8c610cfa08ac26c8437179a11645a24593815e3322284ccc90d4a1aac2ba8bf308be13d225cc6a50d5613bc5f880ad014606e444f85930b361dfc5968509183a15cc47d84b9185d2cb644f858b18b62fec64985730cfa08ac47d8ccb190a10dc5a2477f913e0f2c31084590ae63192284c555015a028c0dc804f00a6227c2c4858b0efe2fcc6278c590cfa08ac1df84d7179a0fb45a28b9b0f960f443fa85088eff227c2b988fb097233522cdc59325ad12e621b84b91665164e5f880a3015e227c2c5858d08524d346158bf91986331c66284d50326311c2428c11097e2d6a254c12b036906e605581b909522f640c38bec895302ac0dc8b7917d219f45f780a517aa08ac5f0845f17ce16ac2c9803f15f612a22c9c89f0b12162c01989970b262f7a254c0ab03722f6c0c08bec83732de405980a1172e2cb4127803f00fa08ac6538c83037212a46238b8b02fe32ba254c24b18ea31dc97e8c10837302cc5cb8b79049631d4596822b190606e403e824f00a202843bf84a91856166c5d08313195e0e8c64e44a9805e0f4c25492e69743014405083190b352e5e0528bfd172e4e4c3ae4b9780fa1aac975853297170a1404f467d884a19f25c0c3bf07d52de60588c9696d3058c0a88c0718ee30fa4d9c6a50d3e26ca193c0bb064d2d76111905896b71a9434f8b690e222dba254c04109512d66207847b211e1422596c0b326012ca60a18a6883f331f40fc8c9a913f32e444f86250b124aa42324b239646336a2c1c583012d227e44f8cb88c5f25b45cf8a1b14ea2c44317948e963f1a942c4858b0d3e124c2ba86011d0a1c5233ec5890b1619f471d4b1b8942132a58ad2cf12da336c5918cc895bb04cc0814a8f8d5614d24d9c7150c4a1624310858b0c022ef434248fb986623ec26984d5185123ee65e84d9185923e609291aa87a7010406b83d2913f1074963483d980631740b68bdc8f6b031c3d7c13303691e5605f81b48ebb1aac296475782563c123a0c41917011b5601f916c8d8b108c97a45cf8896152a2c1c5890b164b52254c0cf2025121601f87948853162c2c6882e87ff02e40da43d38b1e163401784a88457084c140822a87830dec9664327850a09d2124c6ad0d3e092418291e8819718943108ba101962cb434040cb8196188485a900504ff085c56c40cb8d4a1a7c5db80ca83c317342e5896c819709fc389400983c232840658009061e162c2c78b2900120df40f0875d19b6189431485890b1609fc14882b3039618020fcc3191849032e193800906fa162c2c780cb03f2312c4f340cb83c200241be86a50c4a18a4310869f052209fc38986810195002600483c107a60ffc1b586250c4210a43428583090a2ac22c1c6a50d3e0784389858915ba1af431a85c90f6a2afa214c58900122b7435e863507820f4c1ff836b0d4a1a7c0f087130e2a109c2e486f50b1623d447c86210b1a2b9c30281fb0852160c2e78ad5157e4d3c3da86cd1561173e64b8ca118ca3324058811d08ee3f7a2c1c58b15c619242c48add0c6a1724238927921cd10a600483c107a60ffc1d08cb287ff1a9434f81e10e261c5421388fb0b1218a4310858b077604cc21483ff0c0910a631286210d0a031c8ec43d38782002431286290c420f4c06586810d0a2b641ffc21d04b50f4e2c5800915c6162456e8ae90b9a52ec65983a100122ba41e086250c4219a45c5868515b207ec1e9836b0b122b7435b858b15c6173447a88f903c2325c6508c6519a202c408e863521ce2144407859508161d4a1e9c36b0b16002457186d50b122b7435b85cd09ee1be441e874721cd0f06004832783c20c9c15d81ca864f0aec065c58b15c6162456e8b1f15d100260658009073e32ca0e5c6a50b12162c34f8b150e2504f62c5858f042607d209dcbc518a1041e1ff8c7a8013173c3d780cb0b9e0e4c004836b0b120dec52c8a89059218d435e89868013173c312862900120a4c13f875d19b5002606585cf113e0f4c19386c502720dac31485830b1218842c583930eba078c4948925164a1b043718635027a04ec83085370e4a41544288849101e165c2ca81c903960f0412e874100124cf43ab842b0f6e10a40838b2e913f173c3d7c75d0f5d0f4e16c86290c4a173c87d81e10b16163c1e985c3113e0a4c0fa827f00e603b43ae8c48913f1e54622828b179d1e56018858f0b1a020c068802487a70c9c16c86290c4a173c87d80cb03c216242c5858f113e0f4c039806703ea076c1488c3b15f60d543ca8a8e913f078431286290b160a4c7df827f0eba30521e9c32705b218a431285cf21f6032c0f086ab0d5a26cc44f810901c20f4c5cb8355151f2c4c07f8c25183e0b945ff43d38d4a189431486ad0b12162c2c7869f1f7e4b340ed829100ee0d541e381e3162603fc1e949b38b1604144d980331f7e404c0418bce93672e5c61d88c986aa543a44fc32705b2173c3ca92cd0b9e1d7444f4795819607843148621172e30ec1aa8a371ed20e8499e8549198206b458e432785b218a431285cf21f6032c1b585890c42163c2c683270f2a227c966827f146e0a4c017933d00fa0094a5e92bb01ea) (ReplayFast.packedGroup 6 0xa043e185470f86116c36082270c6200cca48902d2996212447288d71ed6187480488e10d2608223e1c227125a234c3c9c6bf12d51e16113864b00f621ec43f86bf0a821e1481288728f0b01ec1c7887286d3089c03d878510f621fc43a946510923dac1b44785844e1e1448288dd119a1afc3e14785844e1dfe31884b986e210c222dc227114622c435f949e88630e1c21843698e5621ca115c37704b1089e25c845b005e00cc113836b1055089e1158785044e194c3bf83690c72444436f88d68f0b1b0445842278efe0da403d88710d8218fc31c802f006620a415d90f110ea097416382270a8e534a3bfc22b0efd0da611584b906d224b23bfc07b005e00cc43f83871052241225cc22b12b9116e1bd8352886308a43c24353805e00cc415422b84560d4c02d8430845f18ec117443180f600bc019887311e2194c36984310e5a0e1c41488cc886300bc01a885b0e8e519490588d286a723a4115c07b0456224c1a9896d239a40cc48e885d05021e7441088ba86a701ec11588932066216c3a3946514be26ca16fc033006a18ec2d1822f0b9222d44d5422b80f608ac02d8899239a21d4017803310510a060188033000a0dd47cb422f806600d4a4c422b80b608bc819885b0e8e519401780350456482c456422fa066216c7c3838d233608bc02dc63f00b508be0178033045e20a4490422f942a2172115c005006200bc019822b239a0dec7cb882b123908ae017803312da0dec41541bba06e3ff4a48407b85021514140807b01ce08ac1bd837705021afc25c81bb292221247b5807b114e1cac07388a2837701ec14081bb06a626820ddc62f0efd01ee03d8281005e00cc118835304560dec51b862d0c8a06ec11789790fa624fc45d854509420822117c22b06f60dac3bf86d505021afc25c8701109e21247b5872b1146238446d82c709424f5c472845b05bd06ee03d8345001a002c25581490a6901ee3f9802f006608c41a9822b06ee28dc48e864511fe12e432582810d7e0994018802f006a150431c949110a21fa467b8ddf182e10c421a87fd0ce601ec0dd822f040a02b43c9829e8fa71dfc4ac86c90fa526ce4cc893f0d92169a3f9c0310066370a361c0052235169e01980350c82167a16fc2df286a234a16fc791109e1f8414086c30b0a12e41e885a70fe617248d088db0dba128458d82df1061268607388ba8ce3192c33846d5806600d436a4959806600d47a487d285030a043bf8033006a1b544aa494f829a052c67b428185022b7c1154281897221247b5828111ae3d9c2a8894e850321247b584b911ae1b7c937877f0972191c325864f12ba256486d85eb09121a1c140846a92172554470948912291dfe4d084b912161dfc48291cd11ad242e3bf890b06d608aa485c9a10d6a00bc019890b04620d4c153891d04ba1c04322864310a223fca238914921712e44d086b50da600bc01991cd04620d4c11582a711d20dec12e87011146190c428884f058e2384407890a934312e44b086bf06a608ac3bf896d06d6248438088491ed61cac478466b897e3ce214ac2950cd60a3a2ecc0390bb123ee69c8f3f086a3d4a426c5d1132d1f4e1a989988f1718b431a863128be26623bfc37704551dae31887228e2f065c0c78e068b3735bc0c98d46897312e47dd859a8dab1b247a4459b8daa259411888c701ce00c40178033006a0a9c6ef825d0c8619142cd89a08dab12e4317c031006643222cdc3d1128912e625c8ff108d1164e08e8dc88acf1bbc8f145099ce653146f344b98f1e23dc4e18965229e231c191806900ce0d0c01884b928ae372a25cc8f7138625948a788c7064601a40338343072600c4006810528ae371c0cf8da088d323dc4b289c32912249a22cc6c31de110de2b3884c87bb137c5be43c7858e1b1c2a0863906de533c1a5422b854e50920fcc631205907ae1df80590faa47dc1f541b9842e106c2de8604827b0ddc0a4413b882a0f72081c26b053d02a6335918703e1023e8e28005265d014e8d081e2809f1b8c3c54007809e1164003875d0ae6173a027c459000e0284027808f113e0f2c310933d0d9a52ca027c00701421aac02791f10a69013e44f83cb0c421b3422c80a1009e06d2028d1cd1499013e027800700a21164099805f00ea1ab434f858904960c1c01786a50d56162c048901301c2051456e83c7054e0aec47d81cb13664b3c317404f88b2001c05086a50c4a1ab42c5869f00a6013c05481b5207e04cc08183c708c902a644f83cb0c421b32028c00708b2014405480d1151d02a609586ad0d3e013c078805304960eb4181405188b2001c028804f011f0ebc029d2f317ea02a4648405185ee116400380a10c5200641d583af1071013e017858f0b1a1b52003cbf1015a10dc25c850925a210a40038c8f184602b464984d70372313c05084a9015a227c1e58469011e4c52003c50909724b442148bf1014606e4050889f079616242c5867d0276001c09e83af183a2fcc62d8c63189a2f3462c831909ae31545cd828516c209d417b8ba8800f04ec5f880a30372001c11583af17e5001e09d85090cfa12e496884290372013c0298051113e07e41d78c5b189a2f3462c83bf09ae0fb43b587d3000e07aa0fcc13b03720ebc60e413b8a1212e40dc813b0d4a19f434f871725a210a496788fb159104ee09e813b03f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26da48bc00b1f3111ce00584728d13002c344491580162c5a486c00b122d186e005861a9217002ca0b449580161252482c00b214123fe005909891ef002c9c348f180164d92475c00b210923a600593a491cb002c99040fd801603f2470c00b1f3d23760058fb091b7002c94648d78016490a469c00b22050ac600582b0919b002c7e0484580162112463c00b1c3522fe00590a69083002c42048bb8016420245cc00b1ec522c600590128c07002c30148ad80163f2a012c00b004901e60058078914f002c31f92429147009c3a941eb880207aa44ec25f046e08d40a4489996160e341c38aa481f71af407d48938d561a9c35092a6911b3b5c0cd81891c11221e35f8a788c5f0344317487f8716416a25ac133096921ee1668ab890b31abc42c487582862a62439c6bf144108fe043823e90e3109458f484d824a06d2418c6b5164d1f161bf87c4896f10045c04089859a0222256c4ad096d20ae0028e40905300145514303800a0c0a184c00506110c1600283048d9f0014367480b80723922096c12d025e1c623fec2bb06ee4f923f9c23127f91f4e31e94e68f870aac7bc47a9800a4fb23c5c4cf24091cf60028cd28d8f1b1c8db46ff8d823e0a36ac6d323c119d6005842704424272317c12b01da453c0a446078c0e3a4475481a11ae1181e3038f290312366a303c18d0316362a2f6c371293916967bd8098869b04fc1a642db9c8e36640c18ea6820707fc16d810289e3011402084ab0dd613c22d1c11f023a1bf22cac045008212ac9c6458589063fdc23393a3241d08fe005823f25090c1e0028306899b002c7da44c580164d0a25ad03f0a4d11d604a8251010111a606b880a86d301c4037860886a7002c3538711103a088c62f431b8d6a1b0482742df8052009c674408f825e023a161c00b28da48e2140c5890c823814138d22f120d08be041871a84570a9c8c3828f0e864e3a104cdd502be3482044c00506f20c0a03dc645046e024412e406b80161aa435784a3096e0092034d3d523e1019e11e809d01110196266868d0989016e11d8290806b002c03c908504421c4a019c63b0bea4e72018c00b008242a2007c5ed0cfd002e005800f058600141bd9482805f187c3138260801f00cc1b8803300620c84017820921ce213c42487e31f4e00d4475805b001e447447b400f806600bc87388491f4e00d442787e300620c84034807b001e07c435e90cd0db2213437d405b80f6223486688e4806b016c03d8899219a23c2019c033006a1e440174035845e233402d89210db201ec43a8209124e00c41908069001e07c401786bd0c6a1614428884f101e41dc3f1883127be078ca1785c90b2a1bfc25a8904806708bc2a289048063002c0198031218d00be117800b006a00bc7ca8914805f002c104807b00ce0194018802f001e00cc01a806900d609c47ca908906f608ac0f888e1060220ac14c837f06420ce49f08999285e193416f899684e3002c03d80351f2a221a117c281001508ae005837b2849016e317800a80231b0418d400b845e016c104800b137600444939367041201ec005889d0022249c11788491f4e0e148cd401184560824005801106d22512008c20900b6002c4dd807b113a1934117806700ca01a4035801113860ddc11a92f911ee190c92f9088802310ac104806700ca00d4034806b06e61b541bb90890f863c2a005c00b002208ae14c802f006608aa006c631291d002e006800b02925372008c22f00b601ec008835311260e54474891d06de09c488e89a686a73d04318801106fa08bc360807b06a611a41ca887310ea0b141b7898688d318c41be86c1247a193403d800f00d20e540f888cd06461b6484b926103c61724a17435386fa01ec44c923d072a2482008c033006a1cf434e86e700d6016c03486ed0c121694008927f07fa1e2c11786c10cc641fc29b84650e3a11c4428884f0fd21f8c1a9896d11d226643e9936286a701ec33986750c9a1fcc44c42df8dc61ea2117c22f0412230c463422f80b622ec03d88710412231c007806900d61bb437381f3117222fc304910d1145016e02d835306ee11d43fe835306d60824019803505be238447888f7119a18ec11785a324ba0b1c46b88e50b92236c2c391dc85bf0b7c48582090c76517ca74846885bf01ec44c8921133a433484f82de88eb181c414887b0ffa0d4c1048927045218d41b5802f006618fc15d825d10fe0e1423a487f841214dc2a389b5128921ee03d8872905301ec41488751132522443f484d841201ec44e85c90b9a50bc44648298ffa082430389270c6a243491e46078b2201a4035863f057642f488e86068ffb00bc01988a300b622fc41488a7291222c2138c22904e11fce42687d38bb617344d347c3841225141e889648f0b196424484648d67054c72b45a7800a3e5a113c36f086108263c282090b4e089c03d86b310fe21d4439838312d51ace3c282270c621acc25c88cc8d6708242d382270c9600bc019838d0f864efc14c836b04b1169e35986bf0d7a169c4aa47c38412089c318864b005e00d4819838d10be532c3f48537280619ca3c2c3690411116e1b9911086d300bc019823506ee4a6a104c78507220824113845b06d2234c478947928c90da6104836912d6089a22dc20906d2089c325892d11ae151c81243698d6a1afc4b0420986d2) (ReplayFast.packedGroup 6 0x17242cc864905020c5c44d8963009225fc1a787eb20ee01a21a7c6bf005a00a43ec8b1a862f1b240168029062e20543f3843b12c61c5440e86bf0dd625fc296853716350c5e2cc802d00520c5c3f289630d7e01244bf86e116360d3c2d6853712860f942c242eb805600a41908339118a1b0417543178d923e9c18b843b90de23342eb84cc862f1c5435488f5062e529c49243178726401a140c86f0bf61724324802d005213dc28988bf11ca258c4bf86bf0942132437087eb20ee16b41f280691136026c9cd4069916a23d2026cf41133e21bc34c89b8808f00042cc817300d2011c02481c7009a154c4bb404d8aa623641c787931295012636485130dd61c4438a85f90bf60d040248045050222b2024c6eb0a2612ba023c0010b3205cc03486c90c9e1b6c0e380470d7e0124026903710b61d1c138c5452921013635f802d113e00a449e8541009a1f841a7806512ee13dc37591790b22034c9a38ddc809b2174399838f11cd0126320802d113e15247f193d51c1a0132023c0010b3205cc03480470a3a146c289886b009209c42fd88bf0366441a138c6410d9200b444f91cf009b120c2a4827108ad012601680291bda3cf48fa911f0a69011e0e386db005600b4014895b206e217c3f48047085637b475c8f3d1eb24d1c2ce85911e8e1c644a589d70672170a023c6310aaa011c024804d005600b449583170b92513c23d87dd0fee143c79b859d1d690c5e43586c90e320fa42a48832850323342eb41c78bea4302034c9530b0e1b6c327806911be00b401486bf05023ecc42e87e1038e0f942c88971069e2c6c49a85370b090a06016802909ee144c4b884a109921f947b587df0eb21ccc18b84dc80d301a4289855312e101a6013802d0052154c4b8859127aa51647b9934725de035c677810500da01a20e3c6db0d7e071c32786db005600a43ce88170b5a172438c8321067221a445941e98a2616420e3c02d005213dc289897109423fbc8b884c880970c8438c400390b61d1c00840018b320a044be88431382257c4be80010fc2213ca3293d51281000635f864f0db625f42aa8001008e0124026804b27aa250431c854109e640b40e388511092143483b8f6b0ff61fe43c4800320461ffc1c781e8850305cc4cd843b1282120c32084cf0a921b3470682808877257c35f834f0fc2178a0b9c59902e618dc26586bd11c620443f6843b069e257a21dc63711c620443f687db10121fbc35e8555004e00b44af8541087e10ec30b847e8b231bac93944cb82e616642c8863711c620443ed87c1109e1fb440487ef0d7a1554013802d0f4610fc21d861708fe252c8bc85df115d11fe0238049009a012c0168029038e132c28686930ff21f44001847f0b9616b23d1c5370a823da44a545918d7a18dc47188110fda0d3c46a85991e821af431b88e310221fb41a788091ed6258c327848f8aa63eca1a7c02d0052150458d4173869e00b401486350d7a238c40887ed0f4605cc413848f09ee132424f8ac4891f18d4471854910121fbc2c8848f0aed16462c8887910ca20cc40e8ac490cb1664432886d279a219a43cc4930b0206cc0d888db002e0f7c4474869858a0baa419c341067e233424a8580904f18d447188090a921fbc2cc887d104e256c9e688d4904f124c2bb886b0a3a146c45d87b682e718d447187c1109e20443f686bd02e624ac29b802d00522c6c4979179219622aa0b9c7a310f218d447187c1109e20443f687710d7a24ac0b98545104d0d361b8834c904f071c27b857a82e7009c01481ab125615144398173219623f409c941911551e8e31a88e30f82213c2cc883315be3eec4a1864f10d218d447188091ed61e8c49e82b31116154c413892f121a4a22413c5531ed224ba3d1c63511c61f044138809005600b42e5944f0ce22eec23882990a6e1e8a445cfb311a120ce016889f24591f662a289628f471fbc7b5902910660df40ee83b707660a3c2bb81b3067e00fc45f434f9282166431a88e30f82213c40487ef0f4622f43ec889711de22d42e481e109260d3a420c02b00520dbca5c47d9a07600444b647a38c6a238c3e0884f21ce1f643d188968fb3453c3ec47a38b3218d447188090fde1e8a3ecc371123d1e8e47788b50b9223cc0f04701a156238a174c6c1058e0ba234cc2bb006617d40eb8687108224141a087188b33255c445893b0c721e8c38089a50cb2009c015802d00521afc2a2872510a2213c40787d90fc21e742cc843b09962654238869905da22dc23293471f29222e3d18027005a00a449f89570d7e222c3dc87bd0fc21dc458d8179290225ca445c701134a1964016889f1f9e222c81e81e30f4624b249fc54512ad238e015802d0d7a16623d1c701134a00b444f903d0f451c064718701127618c4013802d0052151c391884f10a61f843b88179027214d44ab849f0d7e132a471c701127600ac016836b06e2078c11a83730a8e22dc5dd82cd132a4104321924a8e03238c0f18371005a227c47181e3245a222c4ab86bf0e0221247d3892c91c700b444f88e3245a222a471c93f10be00b444f900b0cc626bc81988e2927f24fc4078631005a227c0158599132a1904a79888b1fae13ac33188b7135e0dcc471838d24a124fe35f8956925b4334471400b801629fa493c00b15f5244600589109243002c4ef491d8016)) (q (ReplayFast.packedGroup 6 0x25c608781191c49258e6278b69192921b6058886c8ff31f040a581631ced1f063fc8e5081c31f044b190d480fb00fc917807d01c125ae0a981551a412596322825e92c71f040a5896182be340a4afce4b1c3a19b471e495d8cda3caa4adc31906263bea4acce351c2e0c3c712495786720c0a4aacd911cde063c71e488d9e2a39dc0ac8d34806b030401a487b92761adc0bd887b111a19b47254947928e394470481911d21254e68b8d390cda34ba4a3c9471297399c0c28df8928f05fc859494591ea0ee24a1c9431b89149e23e8526928737bc3368de292830ea40e542f5800a0bd438948119e9e3bb43368f5e89833bb46e284c11dc1166e2cd88111ac6060c6fc481182fa204249fc0bb006922364468e56927b17cc03c493b9f923a0249ac09f003a3d920e2cfbf038a0c1a497c53f111524b620f86cc81c31ab435580e0925723dc18249258cc61294462490d80ee243248dc07100da1492489c4270c122436039852491eb04d41a148f39b6e05ac68548ef82c205946784723911618c486c872291cf2ea45ee8bc317ae052c5ed48e58c864a72471c2fd04b90986310862904c1237e310862904bd236e9bd809491b3187ca5648d591b6235446c8ce902e236ea46dc8db02ca05840b48cf291b734740b1816719d523660b794211a19235668394211b6522862ed85d116a5225e44b88a091a3387c77983191d8123363348a850bb62a0a013c029005a009c677458fa55a47ec2c748a19142367c0898db0919707ec0fb8202918b0ff439d48b191623bdc71683131d9922c64588e23061e384a458c31106323b0a070c0e1116122f62c690ce916700e445948b782f606140c38e64912f045c44b458f8b1e1ac2459c03b006e3522457c043042601e2455ce811af2060c70e488d9d0205ec70e45658abe159477446fd911a362c74881831c69185e30b86fc8237046408d8efe9083083c4204593823e164a445c88b012d228608c8117021e37ea3e8c03f0fa1220e1c089e6843f086410f83008147220c6b280a31a09226e6c881831c79225e08e81111b41223e01f80b700f1222e2e8949a910702ac0528ce090fb064c7774879822636aa3edc20b10f2044c3ed487b9cde3a7c0bd8e3c90f3460414f4447888e4c72437c045082a01e2436c0a7015a337a435c0cd020121a672581831b39219e0c581831b5121960c18cfc901302f4404484188264bda419c6430d923e4a101c833040608340ff8ec4840720cc75d82031db120ce100820f04163af2413cec703fe3b6a40bc2e305ce3ab240ac21303e1011e36e80468e2f166c38b881182f606046aa459b90221c5c2cd48119ab237c40ce8e4e8d671acc68b4809883a12723ffc33907691fee75381711a211fe675381571b7d131609880c709891b2e7d38f6b05920e0c36547f7a2ae40ca005c03f00151fbe08980cd05c603a208fc11b023e04846d8444d889a47c2141c1bf0506090a3f5d23125051f9e09985208fcb084410b82ce8fbf0264191896c8e2f05f438b445989ee172422c41c5838a07d23edc119023a367a3ecce4906223c0a3e8c0bb00f11f066df8daf02f636aa3d1c0b901760ee23d0c043042e01e23c4c1ad027e4b74441404f858a013a3b7c6e90e290fee1fd90a48eb305ac0b28dbc8e03122c24380788a1f187c01f804508dd0fee37584ed0bc61c441fd8e84891f123c6848e8702d636d2247c50f02c2123a37ed2191ea11bee68f8dd302be3a2a31bc3890c6d1be60b28d028dc7366c0cd8e488d6f395c73786998cda39ea31bc63715a91a4e0cc819f1bf118de1c08b1c8bc71bac2f146178abe15747a645e3a8e21c422ebc38f0722271a2d6c38b070a0e4455345ab93f20e3c4ea404b8b92012a2d1c4010ea5168608c81211bc9167603b80730a411666144862a8b2f0e444e445918dba154c39745878aa2285a2b5ceaf1de60b946e7450f928e373a279c1b3036213cc488851b0aea1a22279c1b30362236c4888499251d13762b590670e450bee17d800500e6086c997830489a31b5c40b87e3232a16b426886f889af058468844cb8d72262a264c6b70f821f8c2cb86fb03920c84181448f9b6a0594676447f86461b6437e447d80ea42e221fc21d04460c1a21dc42f16490f16327864b22cd0d3e21083c507bd0c5618a8383071a272218bc21f04360962167c303059e07c2175c0b30dfa1be42d1847c85d3162436486b085530dd443d42818c864e720bcc64f21d904b6954858480570484987400180020ddc1b5802b005204b41bd8179114a1b0415490cb109e1e7414082ec855318c4a5e891a82f30dec1b5813f004e00a40bc876f0eda1dcc3ce8fa710aa0aa48c68f71114104b61bd854b02590aa63608840825b0aa41b5812d009a0ba2096c599005a227c01380290d92190c1758f930b423efc1298d1519e634cc2d5812d1a564ca470683f307ea4c92175c02b05d6094c75b42eb804e00ac0168d130b3a349a174c91311661b042ef87a110810aa6015802911560ba447e4281858a232a0b9ccff1a62135c696406980fe0522026c6350e0203ea023c55301fe40ac2474001800205cc0238599009a3d044cf86c900d242dc4bf406991ea0a04371858712c612840344281858a456446240698d7e00b401487590f361f9417582a90991013602680691e82267a034cf410bf2) (ReplayFast.packedGroup 6 0x382213ec03f127d028e1888dcc811b521401e8291011a0ea41cf87a31ee64e5c04182ad0cce09f4232864109ca247405185190d9d0bc60bf8f28811b00f41cf83ad011a1bf2161c631201e1daa148c08d007a108c1d68f690cd2485c224829708c24852046d2091ee501f60cb8d6880c30e041c685aa807b3da401e86a500c22c8c2c4858b0d3e14dc1b584f71ee601f466d808d0e460a44632408d986e061c66b407d8c4a1d04046846e80c319a401e93c10d3e18842c584750dea4aec2138b2b0f4216243128b5f00c20bc435286290d5a3dcc7d5905105861ebc12e83b907a6001c1cd8265192e32845a687da80f7438c134826d1aed00f67b4807d007a04cc9d68f730dd61c242a584ab23061ebc051942300f50f560cf81a11aad0d6671a8a791e5101ee322807b23fe44ca1abcddb1a4a054c73342f58d66371209ec0e1027a06440ca8d56827b358c0cd8df881c3362c71a818f1ccd01f601e807d275a19a4213807303ca182203ec03d0e1226e401e86eb0e12287c070813d00fa166a09ec07f0145038614b86eb007a1c2450f80e10106028e8fe814906ae48e202cc7231d5500f67b480590cd2108c01e932b0a5204a409a9357052e108c24e844908c2269c1dc4059814604f45418059131504f6051803d25de4cac3d7889a81cb054c35b40a3807a26d44af932b0f5e061c49d405981ae01fc09e403d8a3200f478280e5007a01644da851901460e844d540a38146065c0ef86b685230eac38940e592be00f402c89b501ca07ae0ce8d7881cb0674051c9771b21016628c83fe807b146437585171ed2133c1ac84e7080e152c17a86691276484c215844300b2028c74982df1b7e3aac7408e9b1d2e083401e80e50521016649d800b03f60b7c6888dbf1d023a6c74b8291015a03940f5403d807a1d3c02c87c70faa0f520f5c03d03d5101e7b4854b0cd2145c7b489af24260d6427386eb05ea133c215844908862a644cd89c1080e3bbc0c5818d1af22a1476f49c19ec2062c0c68d9d150a3caa203c4071545266e4e0899a95470834058803d004e1d143a787cb0f8e0f541f64a999e8e062c0c68d8f1e3a2a1605e8461134d0fb6694815f1bbd0f561df83d507d926be1ac851903be262a1accf690dd621a44d78359127526be43486eb1ed2297c1acc54b052e1124230931708be0d6427a86a128750bd617a91c4852f0a5c4d74a83817e1eba53fd2ef130d29e60ce819f1b150a5e14b950a94bf26d40c3895e94a73c9c723819b1b31262e49d86b7030226d22c9c6a51315045e08b85928e2f04e438b40018dea000251bc10f244d25e606e897890d7043c435492782561e522fdc6a7011d075e2fd81d6811b00fc493404d809a0232081c03b020528861188a368bbb0e242ee4a1f825e4c9a1eec6b907b9285e3608a1e931319244c44a1586aa0ee24efce7d1c2e060c6bb49c387220e242d5495d92ba3c7a4e0c70d137126ee03c88f7087d26e628c94fa85233a6c98a8e9683db07b41484875812e21d454849b78c4a11aa3e0cf3f0f823b824dacf51241a3bba4d9ce8b1d4a05bc6de48a19ba605a46f4489991322284598837f15d1228644c8a3a8ef722843bd4671a012403433849998b1a162c3128f64926b187c31182909227244c05980b11dc9244e73f80b51d390a0603488d483af075c14048ab805243aa252c01b038620e213dc27b025e3d0433184a50a4921a64348e511c12064c754487b817a09d2434c8ab02f60604724415b82b63a9c69a814d1ced1dee65b8b568a4f3d840c98e4a88eb109c94e8600883f0ce41dd4289933239ba13dd137083e149c23a844b0512113c13d92fb24211c6e2138f6e8a4f24d44d989b908eb107c14480c11186198c352847484f73f9c13d877a852f062c0c38d56851324d420f86691e820a5c293911d0cd21c6c9d180b725f6230c99c82890d4a48948f8891310f51c6e88e8669122621a214bcf41136a26dc46186a50cc626d4211841f1e8224d414b911d245e1c6a4dacf41126a26d24dcc9b5136f120c28f49b58afa147a293c44b0a4d1c6e38d80949367107c8b783950a62267603f8996926b24d41d3916f096a0e9c39c86a7133924d67a0841f096a15c449a807f0a0a265e9ba8148926b19a47a0911d12264cdc25a8571126926564ca89971b7d26560b18994852f0a5c061857c926b250c40881570d6d107e20f89351e82152428f441f926a3d044c38133266e107c29249359e82230c3538669126a149c2964935a23a3d047f886632422246c49a49af9c123aa40ce8d70935735e477781a11dbd269e2cc808492c302b40578ee6841308247464527884615bc293489b913624ea4a7d0d7129e25846d7486d99fe057c6d540a390da028a4d2c9a519f237f24d2c9a502ca05844338cdc934b36046a586fa934305940b08cf6933f045c0888daa880f10342038f2c933b15c4296499b822e04746e649999b22065c7a848ab9bf2061c73c408989d644840444453a83e3a3220fc41f08a5226e4a9815f128521a649d8869115619b444d499782d237524cac16f1d19262e34f92bb0e2525f64be83b4835f0ddc1bd81ae930f294ca34497f85a600924bec24f077125e603f83570291226e44d8e9e8ff33a7c697815f1bc51f063368f3282a31fe43e08deb02a236ba4bbc66d1b3925ce0a581611cbd))) (q (q (ReplayFast.packedGroup 6 0x14045a444f98f8e140427c8a748f8f299c27e8a6c8f471e8c3e38e2f031e36123e3c191032a354a30bc6170f8d1d3ea148231257d185e30b874e8f8f185c751479f8f3e39ca178c2f11d511e6e3cd8e788f473574730819b1be91e7e78881551bcd1e6e6f681551e2d1ace0bd86b28f2f11949cf8466884310843d0475d807600dc6ba426984d207fc960470b8e1605fc42b470b9cca06246b0417b82f6252a382c70b0e0a1ac23a7cea90ab63a7a3a0c193033237fa37fc4fd09f22cf2319ce511ae20654748417b82fe05ec71841859e520614724433d90ce350a117c75d067a08bc31988b90dfe051c0a293e7004a0b4c2ea852d05ae1d04353874f22b64b6a3a7c8d525f60b6a37fc74f01a218cc19e852d0dfe1d023a7c22f0c66051c0a293e7004a0b4c2ea82d711aa4bec229816f02d23802319c22f11723d74117874f028e05149f3802503a218ca3a7d2db0e9e26cc0b788a08f1308d47fc44e79a1e219467243e39b1238c40c18e8e87630e4c15382d70762096446c9429038108be117853085033e84182422f89ce4f9c19e878905020ce41f1822f0a5a1abc259923f069e3e3c0a4937d23ea020c23e935f257108be8ac917d03b2179c2fc88f7005e08ba140c52d09664b6c14047898e823c5c7ae81691d511d3e7898e8b25b6058c6e94741812e2a440a1855316cd139e31f84e68e471b04580471b8d7a45ea384c37106e6294237fc6a7103a456c1a080f082cf059c74646c78d6a4f6231bc637163a0e3c54e43e380d203740688f8f10e90f861f183e100ee4c32359ce4f0322381a306c7fb02ca05a469a453b8d7e14ea2fec9951d4e05846f5442f885e25b22cad1c70b29178633394288b47030c8f84595a2a202622b6c8830b550c562eb8315149115a65898b71159652245d64563824221022acd15b0d523e3a29dc6d30a02494a149c2930735125e35a91a48903188c149442d885a2dc427e84f9171d0cf6240853a811b0cf40464491892e124403c42338466009229dcea71eae15747ae44e78a62196429680df296912062408ea90ac63d6202cc5fd00b112062ab85591d4510ee6b7819b1c0d10be2f08b8c880f4734a448b8c87ff160ca5d43e59bda34dc0af8ea8878339e469b81531bd90cee19d8dbd1a1e054c727433b867636b40a68cf48677057c0a58d0086630c1c487426b9aae09ac70b4307884e108c34342f9870a1bfa156c6d30d764f14191914a80030ddc17c86eb00021a7c18387130bfe032c31286290c42146428b90f3055a1a1400582931e0a0e6c1dc43078e1e2ee217cc0010c4a41447b48517000225042a5837b0b2a0c1c7b9858b007a48dc004869f0dd61c4c17c8b2b0f5d0c1e19f84cd0126211217cc9410d5618a4310869f0dd61c4c1dc85c907820df412e846909ea0f9480a42e5860e0f0438942b5807e011423342afa72e181a156c3ad073e22ec020803f0df90a8e15782b500f1000628b85190002165446340fb8a7e4532050c6c114d1023619d807880cb179c419400190860ddc1bd82ad00ca1bac046808f0a320dac00080a112a203ec1ff40a18a2e1bac050851907fe152c2e4870f080e14fc6f58f0105ca0be44e582a314150be61c384310dfe18e452d42e5949a2bfc151c2e529dd0006046800107fd0286364842f223e22f4a154001811a0ab42a580650dd6023c28c8517007a0dac2fa946100020af42fa85ff0b9224444c289bd1265000635f870f0c7e434437a836b09ee479c29d8eed1e7637ac780885110a6000408c820b20ee1d2405082f906621ec43cb82a3170e02d42b640a18b92240c0f18911155a20b405085a2880f18fc868865b046243ec21d891080cb0ddc1bd8b83011a146428b836b055a0ffc032896901f70af4488406589ee03ec03243ff8c7e40e21e8c01b23b503ee31f90d10b9217d41e883ff0876101c07d8a65137a2a2207dc0e701f510ee31f865b108e4012203ca05137a28ba1ffcb51137a2ed21e8c5f50bfe17244889089137a2522032caf914b2177c073884f0fc201941e583d108750ab63db808c81f70b1c1148788811b52141bb837b011a00f41b584f701f60ab4535840716050ab602a81ab0d7e0ab41ff80e7027e072a23ad48102e90ab658c91e710a61d240a0856881f702348e2803d06d60ab407d8a6b080f1b0417c8aba81f700f404691c5055a0dac35f80fb07ff0be452240fb807a02342a291c5055a0dac16380fb07720c841ff8ad101ce1b1c1c18a170f36184c9da43ff858e479c427879d0d8d03ee1ce837d007a471415686eb06d60ffc20387130d922ec424080fa880f13dc1b5803d238a0ab41be83ff01ce0b1c38493cb0f721efc3f0879d10aa019430680fb079607247a48bb087ff0b1c8f388491f4e52041a542ad96062c6452a80e7035a36fa046c377007a1bac597813f06f62e345c1836b15ca2a4c04681ab03970b1c0ba876d0ee63e9c42a898e811b0b1c1b584f7039602341dc83210e1a1b1c50b879f0c6a1fb45e480650796510a046c39d011a280438941cb858e2efc38783b9011a184c3c4408d86fa120486540598bea4e44488403d807a02342c4858b0cd20dac1d483ad039652ec1568059125e3352156c5890b1619a463294bb1992222c2af8cd680b314dc334858b03961c6c27b84710846484c97a85890b164adc02c429190da) (ReplayFast.packedGroup 6 0xeb4342800708aa21c435285890b161a7c89683ab15e61c4a003c455000e00b401a8fab102d00d601686ad006a02341258956811b00b420f403588aa4714003402d88aa001c0978035084621c40008520800f00b4003883d006a08149c98f68805b001c01a820508aa108c43886a50d3e201c2ce89ad25e219f4389400788aa21c401a8423000202344d6860d04a6201c1278963113e162c2c68ee3020e1004290812916d6001c086889f005a164c33480cb03fe1d4a083cc59181e058c65f408d820e239c01a86250b16163422a887100023b8c21186a50d5a1a7c237803f10f602f4088808d05c9044635286210d3e133451092cd0e25041e43885cf006b041c352869f006a1c4c19c8710820f227c1e58035196a115443886f5005a1a9435586290c421edc00084a30a2e146441e820507a6001c4db92fb016e223c13282a503f63a5499a8b1f043604445f192c1020e3f7a3dbc99908a900d601a86ab163614d201ac45510e200d441e8001133100d622a84270e1e21c435286ab0d5a1a7c4cc8001094614641028305006a01fc96688648e23471422a41ff83fe236a22ac6ab0a5a1624352869f0e22162c38a845521363a1433e88710f6e152a22acb1710e2227c1e5862108aa152a58bca8f10e21a94355858b0b1a173c1e984ef25ae4d3487e48db974e3222438c6ab0a5a236c5918871162d2c8e2bf86a50b1218842c5869f0e221c5484d867d21a63a12438c6ab0a5a21c446dc5130ade2662438ca8f00fe227c1e586a50d3e2c8c59380bf2692236c4388710964f15ec591ca8f16462c962a4934896472a3c9c9857e963f00ec01c8c2090cb189431486210d0a2cac41c420590ca4b9c61c8155180507fe10281ff18cd205e5f2881717ba056461c4b1b8d4a1a7c7d5941b0e292c5e34f86a50e2a0eac1d788de96170e941b04afb81ae01a200ac01515f52bfe69e816b19bd093e127860c95bb18943108add0d0104766328c1902be093c5f84111822231440898c1c8223044408e8c2495f7017c0774adf8c4a188434083b915bb2f043424ad78b72180255cd1bd02792ab69a685ef115925664ac83110631209e1c5838515391f5689a80988c6708d427f41898faa209a0bfc633031205fc6b14aa391b2096480081da907b4b945ee8c5302d6300a306cbeb1079059e306816694cb08dc817495b9d9e256c71a4973874e04f2423c84712e629946df407580ea01dc1a1414b9d22376c0a58e668b2f1a0c2cb85f8953318c426e4a918d0e48743424a89a6561eba2cbc38706e6165a2ddc5bb0c012a161dc863f200a0e6a53cc0d100d125de06284a8829f053c4bb4a6f817e52ca468d13111a202622f1c6eb09da282c27780450bc60d4a48ec91d09dd29566ec815f1d1d25c652a8f4c8547196c151921a90f325c443c4a6d8822102479f43ed87da3a5a526c55b1df92576014802d1bbd1be696d8f7286330c64763414f829e3fd4728414f829e1be20b8c95d14de05c40b78cf682bb29b4526815d02de36ba537cd2102da3752536ce5f1baa055c78a49afa7260822468c9af11a2389c1898ec892e725cc0aa8e50841308244d0c9a11a2205ac6df4a65829e36ba52ac66d1eb529366f58e7702aa3c523a1c1130e85047e958811e948b376c692816b1e1128be03d8edf1d7e09bc6bc4a298c46431250fc65913c21a123e3c0c10f8d26be4688311061e383a3e3c9af281d095e36986df0f8d091e12382570c55234e01288d315ad282e34e86a109dd19ae6f4866b1ea9047e118811f04b91f1e36d8ae08e870c442ec44e189ca1382206c74314163d2c2068f2e8b7b1f1c2de83688e87103c50f411fa30e1d0c1474117822e047c7418119023a36e250fc40908223cd2505c40b08263cc2286c40f08f6423c2864a05805200b46ee4a018a32145c03c493d8be224f2479c2b923e123be47788f2902f2f9462942e1902e37041708dc6894b06fc25249e388ee4b024e5c9f5141e52244f149c18ba2176c51449b99652025a286c40f0a1926ce2058103814e040a4d7c2452449054e6e68e5b02a634624d6c1350a4126ae20b9388934f2bac35dd1cd155111fe35d847e83771b4c35a81ba933729bca448a488bf30dcc1b889c887d31b242fc83e8932b47c42d1891b0afd261636e89848f1b1ad43608a748c1f214c36090cb0c1e1e324c7c6b5131d0ae615c89ac931f1b0454a498b815e1f5a26bd2db23e2135a4c2c6d30dbe2b224bbce8d1a42053472f44d7a2ee135c104495d9a6a3c540b58dea92974d3423345f383de17cca0542cb85962cca4a0c37b118e107a49fc6d30dba2c42499c6bf0d6a2c12497d48913cd243e7d391388c3b076430e443186e218c480484311207216c3a3888089a313542698e38861b50fc18684d091ab197ca0548bd8d521c52450cf111c56135478b404b80964ea2441c5c90fed028635f80a089af05ac26b4865a5ce314a42bc65b05563fa2423cdd51d1a052c72f472786e218c439348458e8e1daa0b3cd2102ce3c523acc70707711bee3ac86fa8bfb26542fe8f148eb31d64687816119e9210635b893b029a254a419c005060a1aa4389482d8d421a9c38947e788461f9a359c95d1dbd03964a180e512a505ee359817b1d1d1fee26a84d31c051f6e3a08e4d033e37c23eac20104163afa3e3c41b26261e8237fc6ff1666)) (q (ReplayFast.packedGroup 6 0x207429a9393090e122c266881d0a6a1c642e484710baa022419d8631085a513c4d0884510490226243848b099a207429a81390e3217242ea8099067602241c79131085a0ec4a1182f707b60e6c0b285e1168e2db44de8b9c82e70b4c43440f38afe122c079826109464e4c2ea829708be020c7b681730292057c0688de713ae3782079c0f3094714d4449886881e74e4c2ea81450946135c07983550b3f0f94148819f2005128e20082968677121c24584cd01121c641499165067604dc21f87008677508c8fa8e892571022638c808925b604dc46e82fd942a0eea130cb7117562b2c58994a90491059607f84a319fa05940af8e291b5210b48fa80d1000a456c8b282fd2572100499289090b3d0536130833b25460532003c00714c9138600384e08f8f001c3e34247800e091a382c0070e091fae00389368fcf001c82947db800e52d23dbc0072305166600385988f53001c3f54283800e0a0a17dc00705f519de00386768f13001ca794243800e090a2fdc0070bf5023e003808e8f07001c90a475f800e48e23a0c00729f9034e00380d28e63001c9c54727800e3f3a388c00724591c2e0038e148e07001c9ed46f5800e40f2362c00720151ac600393848d5b001c4144081800e0202355c007262d1a9600391fc850f001c143469f800e48c2347c007245d1a2e003875e8d0b001c9194681800e1c0a042c007010919fe003883e8c57001c315467d800e1ac2018d2ef0b120cd401840898e32459404446498e4a3f14424890f13cd18a619a83370e0118964c7949116c6177c54946218e421dac8a4460d8c6221ca2f9c0b52811173e0f389de8b631ad435f8b8e8b3b0e04a68459386d2226a2c6c37702c6412a247c01d0046180a184c309091d162e1b885dd0d161a3c7c5458986ea20aa2c1c38f2515157e6bd8d7306263532290c3750ffd0aae8da9197235a2cf20bbc177235906f631f82310556238c0de45178532425227acaaf239a2bd2258cfa7294e0262251c0ff0baa381a186c6b52922213c3f186490ba20c3441844858c961cc43b542d3a5460b4a19ec33d2839115655d8407160510b607992db096614d21ffc96d22920ffa214cae303c652245c44419883235b40c581871aa510666c98ea08803020c91442058ed60814a4843ff8da602642ca8407028245fc57a430986121bea1d4c729138505fe318864b02fe0ea43478f8b12650fee325863106360f4c58085dd10922a6c7b581a282c70e4c8a7837711e6058a1e9c31b29210f1e10692c082ff18c40bf42f7800e0bda1d8c553028229cc5b68b4707120f1a19dc26106750ea63258371126605fa102c371126505ee0bd82050fb622dc6f9414d9bee33f40a68e0686a74ad4814928b15c10d464448b30861306340d08aff1acd0bde1f1922f05c909fe29a846b13c212c4313827e82ff52442ee8849127e16c203ec17f05ee0c2403e8e4c861306040c58d5a85ef1c2c74742d384c2253a035d04305a601aa173c9e104fd0b9652a8d22854b001c295918285271a8c45e4261a67a098213fcfd5129509862cd810925a6042a12ec555085906be06e81ae84a7536c3d4424f864221e2124c5450e4d08160c0874083ff0b241a8416386ee0ec2097c54f227d04761bb8788822319842f940cb859a2482046ca0b07f501362a3804c805b1a841a94009926a1fca003c6ab0a5a00b4004808d12ee07fc08e812f0012023400382050222032c0b142058c4a188412941ff805a0eb401683a9023a04bc046800702c74b3c12e8096823b00b400386250cfa2ef420d8464805b0024016812b023904be004808d000e1a94355851f25ea106497784f4823b058c004402d805a002404680070c4a188434081ff18ca1b1466b8cdb19a215742c1402d8b1200b4003812e805b001c2c585890c022b7c0168375000e18942c585890c021884342827f0d4a1cd431480090d5614d42428292805b001c2c585890c02002431286210d0a2b6403986ab01da14d2004c02d023a00241d78249075a0982016c11d0012092c08883ad040a1894310867f0059081608e8009011a001c81f8bbc820f0dc40a04009811a041c00386a50c4a188439a86810012335c66d85510b05041e08e808d000e041c8968ad8823b093c41e811d0409097666b8c650aba3342129c67f03fd093e046820502220aec0ff4205811a081408889cc840b1894310868503ff001c1ff8cd71992157c632402d99b6001c44f83cb0d5a16242c58a27061200b4543412f8b16180456e83ba81970bdc130408d811a04bc04680cb0ae620f4088808c8197032c04685730239032e046812f0195058e35591f50a6904be2b786250d564bbc96885350852121423740cb811a001c31286290c42032c24c86810f06087412e81118d564e4c29a40cb8ade032a046c08d025e04440468571139904be7d58a8e8223152499e89b68197001c44f83cb1766032ca5d4107800e18942c486210b161a1430040cb800e16242c58aa1019502362bf808d27862a3a046c1070afe023435688df25fe0ebc18241078afe2c94547408d87560eb404640cb800e16242c58ac6811b001c31285890c42162c3428601162900d62ba87b4805b32b460c82e718f100062898000800f1154003813310e2464c4388455000e00b454188de805b1154003887100021f9c31280070c42) (q (ReplayFast.packedGroup 6 0x9de40d87ab0e96063c13b42b384521b840f3831e82fb05f46ca42ab84220b3a03dc07b1dbd08de11b81e11462176c51942a59206160a11bca2d138228aa119c23704650a462888515117500c60b9856f003a145428888bb0d1200c42a484ab0a6a3eac42b829105fa47cc0028375059a169c40291e51f2a4c8a148c39b01e60ee41db942b23e60bcc1778005100a48820bfc2f11cf105de23584670cbe3b8a0a6c90727423fda00ec03102e600742a4891b226e163407b4107876a0c9c1dd401d829a05cc018854901e650ac00e856f0a92246c89b853710d20a5c07b8fab132a50cc9558135020e0dac1dd82850769041e4c282ab10923e9c1f28291033e05fc176401d8ade152448d91370a6e05dc88e827b1fe225b48a4801d0b361c5c7d58995054a114c08386fa854b272c3ea809906d60a9431c8b3b168e534457a42a58e4a3f144278b0f160605047ff915c82ef15bc89b8537178e21a409c8fab132a26841f282910ff20fb40c38176835f1a1c9a583ba803b027c00e8924829b00c40b9890d029a06bc0f4c91b226e03de07b8868835f0acc8a78393128905360b9856f226e00c4079814d0e52215c1d4839b022105ee0c38e90829b15240a6817b178d053629b856f10ae05340d7817b06e22c1a0d7c63903d216c40a58b07027e19220a6c6390ade152442b913702f605340d7417b8ade53520a6c14b073605347d5817a83d344747718784835f07a44398b12829b07a40a5839b10e60bdc07f8aa681373e9c1a6403182e6144c89b8549029a09ec04d851d0a3606bc01891c5054a0b4c5b88abf052e03fc99e829085a713dc29b82d316020d4c3608a6686a7192c580868d008d0b4e29b82d3147e27642a9837307221212152c173013600c428d851d035e15240a686310a2609ec27b8537054a0d4c1fd8a7706e6039c1628a1706420ddc46383ba87f714dc27b827b00620d4c89b8031238a03fc14883c58d1e0a5a17bc2f71bfe36940c5815f1a9a4cf467d435395622b2c52484a106a500c619c80311f5616221a9c6bf2956177a152c6bf0a92144c27b85370c96524442788490fc23dac1528b0105a744dc4ed829710d20e4499e8fab272e400c104839d05f90a9625086dd098e1cb41be852101ce175a0a6c2d302e6026c93b83450a3a146c2898549028206bc04c913706a60a945b680ff029a38c47038fab06aa36a40b08e2886a70e3c1c58a38854b026489b8537054a2eac5b184a10dca03fc31c814d1c6230c47d5835506ba41547c78a92854b026436f82a5168e286431c919d10b61d1c865894114e50a9604c84f709420a945018653008d0a9604c82a50dd2128436f863906a618543238653222a28ac82a83b189d6273a1a9c4a1008e0262152c4a1078a011a0d7c3930562245c1db875907721c3415241119e523a440c38e34813705cc0d7911d06a6026c1be811106070ea40a5c5ad0ad9044628e851b0ade0ac40888661077222fc3879187016e0c0a04dc173035e1ba404d808f0296400c4be80690e1a1a9204dc513226e44741cd8111117e026c14b435385a605cc0d7911d0a2602641a98b2f171a16745d5435385a605cc0d7911d0b2a144c89b851d0a360d4c4a381391f560bdc2a4894107610d4e0b9911d0ade0e6c0888661117e026c23541af82e6146c28e88c705a605cc28980f31dc606ba1a8ca5f127506be289856f1e8244dc1a8846728661194347839b0c3e189c12f875907721c340d7817a86a30df42ca83b90e1e24ec0c689b4867718e431a8b54835f06bc3a0430390823eac44d42ed813242340a042d382e6147428d856f11761a2438783bb06ee05cc28e851b117615bc344870f21e62a12161c63b2182179486985f711d1098636485e70c8617020f4c1e91475013e2758a7280970b14025804e84af1b644c842498e462aa2029c5c90ba2014a121c45512d908164d7884683d3284c49789f882e715fc01084870916058ea6e9339108644747f8839504ea03cc1fe883a826f51dc41140f784ea0a5a079d423091d013615d884a804315fc244802080630dd448540218a9201340798021095615fc29b8535272600c437c89a10c4221247b580f7026e25b207bc4ab24da095c18d853508e2192c1618ff305320df41dc903501ed04de04c91cd02823d9a07bc4ed08be0a5a018c4ab0a6a49b423880310c520ffc318864b040a214442487e91ed619cc28b83528113035c0ef902101ed0136010857f009a02245b18b8d28ca213c3ce84ab0a6a25b45c68ae7085e20840188a92809b15fc01084ab0a6a4e4c936848b0a6e03cc2d8949110923e9c238804d0df2135c4d08377178e04dc1a8404d88e200c45e38137009a2f4209bc989085103ce2bf80890041013609c89c5171e2d942d88ae901e6213c424879d1f4e529c598803115a62a541b9804d058a2f2c17683772002072401740318916121c31482cd00620dd417e830309da117412140f395d22e3c5b285b10c4a4074124836b16621cf40b184eb039228ec9828bca811307a420b94590956122c9368535099a03dc0ef40218a9215fc0798089091614dc0b981392726175414b8275004210b41f2859f07620e4c1fd40218916175414b82750106117c24380050c52100401080d10d4a04dc2cf86f313760a2c9d5416590f60a5a044c57f0916121c0798537099a) (ReplayFast.packedGroup 6 0x29d47f889d1027e1d3452b838105923e343dc87a7118621fc3768a8c863f10d44c540819cca0e8472740678102019a18ec0b909510c36347859a81930324274913685ff151400841d78dd6075c41b90f90a321242168c375059a255a082c12525de0414168830485eb080418985d885e3103c090875082af1a3c0a7409d863a3a040ab8e1d1dde06740cf8d791dbe1a3c04e8d171b8a05ac1d08edc82af04940ab81b505e20e8476f88611cae02e40ca8d7885e33b744308e57019e05546e241eb84b223643a740cf819e488a0abc1eb1c3a0c341788eed02ae395c19581eb10c23872178c2f11dd615c419542f183d6387402084f702e63bbc178868f1af20bd40cb8e5685eb4d249ea88f885e307ac70e804109ee05cc178886105e90bc619081eb865607ac43e8e5683d70bfc18f867b28661a3c1788ee1082a0c7c0f59373268d07ae1788ee1063e15542b88eef1dd607ac77793c31b8a3b9c347867b1a2e2584192842b268e50ca192c40f09aa03340878029007211ec3eb850d0fba1d940808325033e3b6c1d28ede85e30f2c9e182f129f215c426042f1a7863714087831f1dce0d242aa82ff0d1e345c4b0816d1dda15c477782f11dd50d26215843506910c7e2b98eef1dda0c7c04e8dc486934d2468b409d833a064c6bc8e570cf60274317431f833a05b418f8d7886570c747404321a5de387218ec31d1c3a061c777431f8d1e345a18eceef031606046bc8e5701ae408404181ab05fa0522186d2ef1b89001e97592130c7e001a17fcd79033a3bba17bc54903690bc626a8b588447088c45641af836606c403c40c18a82407202cc51300b251647b981af01ae03020d7c51305fd03067e9817280b3144c27840338a9218f424980c10d9a0bc42c080bf006606c402c40c185e200cc2fa84930c7a144c28e86cd0a920d3c02c92970a661a040608979035d0bc62a487d2806700cc2798f21092615243e9863d08a2018c00b824b273a0f7a019cf21092615243e9863d08a216041788017281a092c01942f19e42124c2a485810a3a146c45d42d39aee0c4c6ab416381fe095a064c69f103d010e02183a3073e0e9c33194dd020e11ac23780c9082e058a15ec84304f6084a155c51304f50aa609787f10e8e268a128d2ef0b35084e0b9857a834f084c15540a18142025a0a1c2510f8d02860a1801080870e5c1ca83a7008200fc021865d0142078c43b85cf119d02861b88041074e0e7c01f8452809b100c21a92b3096d011e237880908c900460268afd00222dec93b804d15fa0af45bb801105522dea008c0a114120e440268afd057a2ddc178885b0e8e004453480470a6e1e440d34047809a2bf415e8b77014228241c882f110b61d1c0088a69156a0dd40268afd12a222e409c80a11412194c3948f690a5a2d9c24f8f7b008e06ac27b822e857b013437a8afc834f13ac5b940a1814229a415e8b350bbe21247b5854b034e2dec0268afd1ed22d9c0d186f516ed0af605081a716f629a40268afd04761fac5bb801110923dac2c18ab4834f013457e839901423eec9498b7705a62ad2050c04d229e2bf2026c0a114d201345bb8ab5034e2dec395885b0e8e0af4a22918f16e50af60d38b7b009a2ddc55a838303ff1b7c21841a7857a28240d381ff012e2ad41c082c9009a2ddc2e894d70f56520407f8b66857b07fc0508a6906f62ad41c0804d16ee0cac7db8397288a16cc5b382530dda222c2dd8e3283ff1b9c55a83810592028453480051f760ce45048713045217241b883490f7641dc45a81a7a23a2dd2026c1ff16f6195c8288b67156a03fc372838105920284534813f294e069c3dc81ab0f4e0c74190804c83ff1ca41a28875014229a400281ff16ea17ac374911a83ff193c0ff8b670712110442d87031f0e0d3450441ff83fe0284534800512a21bac38987150bfe0af450041ff81420ce453440a185ee07fc5bd8389058e0b64050836f08650bde9d881ff83fe2ddc32b9051156a2d9c1c0911d16ea07fc5bb8ab5058e03fc55a8657098617243d58703141107fe9d981ff1f76282491e81ff1f760e1450441ff83fe0e0455a41ff956a025c7f88a09058e0c8c88e8b750ba241e20d3c2c9034e154c5bd8ff1223a28245ba8813212221fa0d3c3810dca03fc0d387790eee1df43d38f8710c6259c0ff881303ba186450487330b662dea179c6eb0ebd0bc68148b7503ca16445b342a98552025c0a18ab516ce025c1ca814320fe417c29b830d16e90aa604b8143156a025c0a1839512a21bbc15482d39372025c35a82d3208a0042169c097028626e4191905f287e2dd2165c2f115da0b4c1658b4885a70b4c5a582f322be09ec8798b4685e70bcc5a3863105e22bb452e82d31696523c7f889fc85e729741798b4905ee0b4c5a582f115da0dbc3768aab168a0c8c3e2870313f90bde169875516950bce16990f316950bc6169850516950bbe35a86d31fe50b4e16982ef27922d1a177caab071e1e4c59942ed82e615e2169c2d314ba0bb45a5850515da29745a080fb10923e9ca538aaa85db2d0417680fb10923dac7b38aaa85a72d0429f82d316960bb47bb8aed05ba13ac1be8aab16861b7c31a871a85a72d0429f82d315563a64576837127724232169c6b50d7a2d245a182d322bd0bb62a88b4085a724c4239827b168d0b3e8f786cb0c21))))) (q (q (q (ReplayFast.packedGroup 6 0xcc32b88c102fa010c4f589e909f6283421b89f10b924cfa0ebc9eb0c6200cc35a803113da13ec2a289bf0e3a078c4248f6b223a068c4fc417d8cae230402194ec806300cc01889f513d605f44f7853907ba07940f1417d93d605f401889f500664f544f4946510923dac11392b482fb210c4fc403182fa27bc255925d294214b429a867b006105f60be925d13f105f601986d302fa217442d87e30e8e27ac0198abd044a479c4f885c922b217e20bec1e50636078a019c9f703ae27ac12489f500b200cc22a89ed003a27a425085410912071c0be82bf08b227c2124cf4113f222044248f6b0b0627520ebc9f71e8227e44f781d713ea0924481858683af27dc4f789d513d63d044fc85511ece216c3a3885d1ffe2af4a32812f13e227a40eb89ec84933d042d542278d7227541be85ab20be078c5c9884f04e108160a383da8123024410241ff82de114a0e4c1c904663f520e4c65f0e7d049e466809a8007000c59f812710860b2a093c003167e049c4fd805d1e824ce488e8b3d06fa0e5459c8aa915d6174407f82c90f5505f600e8580824f049c001c00313f605f459e81c9229e269a0bec17d278e000c4fd805d0392453c8bc8aeb1666068c42d8747288a463c59b41c994b61b0402e8aa9071e07220bec05d02fa092452d417d800627ec02e914f15d605f4a4888491ed61cac554417d800627ec35e9445166d000e02e817d000507261b9925082fb05f40ff8b3d00ba18c40e485c904ca089c25c8aea844f0b4410888d483ff01740e485c90bb62cdc8ac805d14b60e441b982ee83932aa40e48aeb070e09940ff805c8393089c0be805d0cd20dd41668aa90dbe40cc42e84eb166e4f442648b3d05a20724374903310be203c9f48261166d089e02e800394b62aa4001903282fb2ce40be822714b60dcc1138a5b0d822ce402e86310db6192c888838d1551089e59c805d0b962cdc11384eb15d5089e02e86311672089c52d82c10b92172c15642c1967205f63fb8aa880bb01749e48b3a824f3fc459f405d82fa2bac59d805d002243cc7bb8b3e80bb2cf402e8127167e269c0bec6f51675049e92e8b3a80bb004459e8b3b1666147c37f805d167e2aa407f878b1c863a8c0858109024e175400c806d0d2a39cc04f817c80bb153c35a805d1672128c83185cd10ba2cdc3f186bb15d613ac554847f14b50ab68ac8b3680bb2cec02e81e5055a2cfc3768b3314b612f459e8aa9217e499c1be8aeb01fe095ca1687a4855b12f459e8a5b0582004437f82ad15510b0632a8938801f195424c800e80bb2cec25e8b3d05822bac02e86bb167d017602e865520a10b0602e86f1000a0b343af405d85822cfc59984bd167a195455491cd15d60dd402e862d065901768e68aeb071e154c36b86b50d8e45ec29b805d027205a49bb42c18dda1d5215fc4550d0e160416082bf00c512f632a85eb0985128e2a6843d23a6418a24fc6270c4602f404243cb8726453c153822b0d1e07aa096c12d1449004e00983ca869f004c1a741d78026075a109c013042506be00981ae857b004c15e42ed80260bb2018c013006108ce00982328587004c16142a380260a8a148c013052103ce00980f28043004c010401d802600720b9c01302e5123e009848e892b004c2624493802624f2248c0131401121600988d288f7004c4a0422f802608ba239c013092111b6009892a88cb004c3804455802613ca228c01316b900b6009802c847f004c11f44418026229a21ac01326a910ce00986748863004c48840cb8026032a1e6c01307990cb6009832c885b004c344442b80262452214c0130c35106600984948807004c48243ff802623da1edc01311e10ea600988ea8693004c98c42638026098a15ac01311c10ac600988dc840b004c46b414d8026416203cc0130561018e00988be80bf004c45d405d802622e2022c0130c05009600980248083004c03c403f8026133200bc5651dc9005610285fc80270174022801300be0ad401f83ff029a0d242148573008a01042768931002e018c00a83db129a150c3354349880600fe022803f1076004c02e80450692053428782b5007e4e54020805f09da10ac00b8063085a25ec4c189311faa1c2c4ba8885002a0f6c4a683910a8610c420c83a9097a07e2218c57328f910b6022801300ba0d240a682b500be01042a9894912d2150c216857309a23d0c26c8e3e885b017c022803f008210643fd84d309aa062c6a84349808a010402f84ed069210b42a9854f132510b64b785511305100e201805f808200fc14b805f00ba011401f81b50aea119a215c3ff008a00fc2364429807e010414b4415830e35a2201c045008210067ac89d71e8d0bd608982f487ff017c02e803f008206d414b43fb87260e9c33d83ed91b211aa174c4ab0dd60ba21e5c0dd12fe05221d4cd6b0316061c6a743998da6499495a43539d22399c0c08f28808f3834023434f800a23dc33e4349807e011441d432b8c8a1a12192c65308810c6e2a8906281371d3452b832501363fc44e8838514c62c34a6e9383063625b409c85370c623f12192c09b0e9a295c5318a95161a0c6c4b686310c961772190c4f91ead026e04d89d1012e1d3452b8ff11eee2a5204dc32112da18c404b874d14ae490404d884886430c8454a80970e9a3ddc52b43218e9a295c32b9051148e) (ReplayFast.packedGroup 6 0x3d601780f505c6033207ac30f06220eb41d783a70146162495085d7102a0e2c4e991b310c2385a051c381071600c2017c02f00c7006c062884c805f0e9c6ed8dab075e028a00dc1b100360a9c06283af074e00bc8b782b700c60a4c803830301ea03140318719056205344568282805f0adc01782bb00360a9c1d683af074e06bc0c08511237a07240b78fed0d5e14b20b7c1b1003603d415383ad074e0c0c0238ddb02de3c9a0e4d05f21d209ec7de88d0830300bc1d3907f036200bc2bb8419054e006c07a83ad074e06049508200830306bc0178577082e10740d882a70302006c1d3881503e23f3425790070d3a4ab40e441f1874e0eb40178047237a4f9c0fe8fed1f364a64009418188660ac42bb402f830207c40178571074e4ce40e4c1b1003603d415383ad075e0e9c18181c9043e026a0c0c1f10362006c07a82a7075a0e9c10c927f0496060210cc2a703e206c400d80f5075a0e9c10c92fb2672060210cc1f104320f448de897284330a9c0f881b1003603d41d683a70496086434e87390301086600d8219005e15cc0d880c5255a21bc23341fd84b607f20f8c02f0ae215cc00d82a7075a03141d392a1048220540f882450516088435182d51fa613bc98f89e11f260afc10c858e857f0eb41d38573018a0a9c120846b0c4e0d944f081b105ee4912145c6a90441091606283a7075a0a9c120857308cd08861d3900683e31abc0f8402f875a0e9c01786af051607c62958362805f08840d780c5036222b40a6801b054e0eb41d382450bd20a2c9508f9b200e07c40ed86a905aa171401783c900fe0092145c221054e031412283a720be06c4456814d0ae215cc00d80f5075e0a2a122c0c5044206c4456814d0ae215cc00d80f5054e0eb41d783a7049a09148de88611f9a0d8c145c30305073bec6ed8f231e363c7478f8121097e0efc9578f28848b0eb4023824d0ae2031411081b1115a0a9c2b983ad074e0a2c14181fd89da006c0fe82450aa61002145c24d054e3ef40628221036222b42b983ad074e096c141c24108cd096e15383af074e0c0c4ad40cf819e38d2126c3a7267109161b98a40843f3bec79186f71e55080602b817126920802103c36305aa3f4a100c59703850726170856a8387399c0aa8dda8303011c2cb8d2502d6376a083c1971b15006e15381b1075a0ebc1d3810500364e5c8fa8301049620ac18286a90e720406181825b04c205ac059cd2319c6067467d401b82020e9c4c683af075a041415381b1018a006c05980ef0032027c18180e080370314082830301c2027c00d801901de0c14180821f0d52060412681c9020d060635786a9123a2162083c6f3000a1a2c1404101874e03a6a098738819f0c4c76740cd875a011a059c5591066538c03140b188c2166424f86aa81571bac0008714814b3aa40558d36808f011c02b80a51d19015e160868f008e34840568edd019e38ac78b83a70489011e1608057020e3c4478b855b1e1e011c2028206808f041c78880571e2e156c78780bd0aae3c542ae8e8d019e228471582011baa043c0148039008e51cc221930901664d1c1de874517463c32023c1071e22015c78b855b1e1e155c78a855d1d1a033c45085551c56117c2308f0d09da03341f783eb096e16a41de8f0b0886011c95e80b10c760a0c72f40cd820e033c4508f111c5608046ea80cd021e00a401c87cd0f961d6c3fa80e90a16040477a83290e8902ce20e81fb016604c40204057820e033c45080cf1c56015c0808d8308a6066c0c0410185a2033c1778e2a80af015c0838f11019e38ac1008dd5019a043c01480391dea0bd476580b30b6e415c3a184bb09be3c2478a81731e2e519c0c980b9051609d472f4057820e3c440678e2b04023754066810f00ae103c2058413080a0afc7878f0b1e323c3400a84951dea070c08087690ec61ecc3ad831b21be28dc281832e86374c74223844302e1070e0678e2b0626070c76542ef9e2e0e941224181874a3c22083c181020e033c100857128ce1a3c0b842c1819e519a083c0cf0582041a168c2010d1e0822160c0cf0f5e02e4a334283819e38ac33d84611e2e1664122c19f1e1108060678e2b040202c472f420f8ae63c12100d3c30303033c083ce2b1d1a061c78b40a58156029469040cf819e3a3478b94750302397c81a8106819f033c78b820f1b06065c100420f9baa1a3c4b58200840f117c786420190c2397a059cef5040e080475840b183263c5a052c0b3016202947878edd1b064cf432282450d55080677a82010416083c7658edd05063c6215fc40508163c341e18f0a855b1ba4378852483870f0c22e844526a2070c315414d84420532138c5710f5d05b60b682619bb236940ce8d4084b73c1c713819d1afd062e12d8261030e062c67d868f1a9909861f1868f1a45096e7478dff1a1206743478d6884933be40ce8d7a844f40841dd407980f208c4322896504b6024c0ea8040844b12cc01241d78ae605ca021cf17006737b40b58d36806300cc02189ef0062153c4f6403383ae010c4f7853f006600c47ba89ec83af010c4f7853f00661ad40be803113da200c40087e30e8e10f43c885c922b227c20bec04313de00c44f6854f0066272436b89d501fe45cc4f54043806227b402189f9006627ac2a98545290e3d742b8801c8087075c4fa803113da)) (q (ReplayFast.packedGroup 6 0x4cd434782350462046a06cc33f042a0eac1d2801b021a3e6c06c92fb008e046e51785f8821b0d0c1d5831682070eac02340d987560e9400d821b042a24d48f640d38106265a031c01b074a07aa011c96d0282099a003c009046a002c00380d9017e4cd49a4802325420b740a58ccd07d200fa011c009046a002c00380d9017e4cd41d28719043a0d749e18f8f103a0e4c108886126921a3c0e8852d0f2a11349c9810d01a6011c04e895d00c604d4011819d081e38f2069c0d32162004206cc36506ce0e9414940078b5e002405f8235266a001c03981cf0f2a00249a481271589001e0a28006811b099c4da896c8047011c04e818912ba018c0118f031daa093c08140639b1a35f46ca80631a8a12fc1718a3e804722cc053819d1b5609ac08d92c0800f002405f8235266a02349a4814b278616241c982110d1e002c0e0802303a607443ca903f0142015408683df008e034c0038f6901b20c820e8c1b1083215242bb41c1801201fc9a480bf046a4cd4046814b278616241c982110d1e002c0ed8025024e0f5c9f38ac527261e54050810d01a702744ae813501a63d4476a8d9b0277103c08141359e6e3b4c6ca8f4d0812040a069c55b1da23ccc4d98d9081973bfc5268f02811b04c41d2821b05ba0d0a005c009017e08d400590431071002e2d78009269204cc3ca80bf04e24f9c01a8255001624b40204057843a098a005c1cf040900260468009046a259412c85af028a207c02b852d01a6049c28e851b039e06bc2be800b052d015e2d78057011a002411a94a312ca2b3c12c94610a56032c2b883bb062e1c1c901870d0b1d032e11a825912ca034a046c08d046a2b3c12c81c106c20e9411a8acf04b202340e08367101a0822046c009019602341dd40cb84b24a8416e8fed15460874a28408d811a002411a829307f60d9a046c00901961c6412c8acf046a02340e08b0a811b032c004871904b22b3c11a94a30442002409a81c1046a0d9c81a8213011a08ba09ac23512ca05cc2a540cb959e096410e8425046a528c302822112ca032c0d793888197084c2a581e5045d015e004841f283200249e193808013032c02b882b046a0024354836727860eea065c23500121aa41b38057027608d400486a906ce0b5c02b83bb0cf61a9ca51896511b2032c23781c71355032e11a80090d520d9c02b83bb10c20964567830b05ae19ec04e80cb049e011c09a820311661a9c4b281dd0a5a152c2b883e1004e10343a9895302d6250a09ac23500121aa41b382d700ae0eec33d8259159e528c12f821d158619e42334009826a18cc004413ba9ea0eea09ad41904b207443568127a0860f6c29593e68013015c00480cb808e34640b58dcc80130964567823500ae20ac18589650012015c4158acf046a528c1108259061623641ad80cb12da02643ef8a9325b22a2c3fb89ce8197015c4158259159e236411a94a306160d6c065812706e6011a065c0571056096456788d9046a528c185835b0c02011c69c816b1bdd00261c9800880af08d4567825903820d841b39035074a0b5c02b80cb209203da02bc259159e236411a89652946088418b81c106c20d9c02b90350de604d409d946109d904d61108259159e236411a896529460c5c0e0836106ce015c37982d7074a40d407b9049095a0744102405783820b5c10883a506b61bc402b8135233e4aac2df40578426015a065c0050d4a0a5c04180ca80e309d443d80711189088646c839504410906a0e88671a76061c19e4221a08e3fb2069c5af028a410c2a593e70a5a009435086a703a2034c0b8421f817622ba10cc0d114f22272103c041066a1622100c5550a022a247ac41fd849238820f8c3a51fb5016629b84550af601642be418399c633ec0c18d0880b3126c28e843100b2146c296803f1059079e2a385450005017e02f94d880b3146c28e805f00b215c4879856f0d0e4d2c42b8cd883bb02d40568d2e83af00742be41cb87060b2436f82ce81d71ad442e885b0fc61d1c89e82ea80cb1e1c03280ea8393196404241c782de14b20e1c2bb06ea107a057c2c9045219440f388b504ee535a017c131005d0136057804c836f0e2c15941a79ee609fa065c3790195019e39880668303071c161417d8c620cea0b7c56f03ad052e1d9801b076903d601d8268818b0db40e5406385a635f202bc54b045d00be09989f28037093403183ad00ae006c06283a7095200bc1538303038619ec1ac402f818a006c2548063075a015c01783af074e20ac153824106b203d41b98a4881eb0dcc2eb40d99bd60b8c78040cf87120e440be40cd8fb23ca2017c01b018a12a4017406192b2256a017c3ad075e0e9c030802f254203344ad82a7102903364308206805f0a9c03083af074e3bec1d68047019a0184017801b075a0ebc1d3837101ea0b8c52882e3019e296482f8fbd2282078a067c6df278a154442d874701b23b3c06781e7237a407c0f140d98532077410888151fca3acc00f81b70c263f4c81392351c6a1a5c3f740cd80c20eb41d783a701b203342fc80f5834e041406740d980c20ebc1d38efa80c30eb406283af074e03d41538061008e052c4308fd30032036404f83631d8e396c6be834704de00c20a5c3a7075e0eb407a82a700c20c647124061902a3ef4950905f00c2052a07ac2a701e905361c7838114b1) (ReplayFast.packedGroup 6 0x3ac0288a3e81d7026c0bc8a3d01d62e4452740eb813605e445488a5147a1b4c39486b5029a008405084df0a724f142a894cb0a7603ac48c4179813647340bc80211eee290a0bcc729013604f48e68a4107121b4c2a989ff0e5d04f64cd8a58826f1c7c4248f6b0346160c56441319fe201c208ec6e504f101869008d68808b018431587db047a08e4022405f9502154c53840418caa01042f7805e80e3230c3768070822b1ef407f854f027e06b492a40c18742011a05dc2c707120d2a045c64b026e19ba017c1310ede00ba030c01f00321a94022402786ee0254109402180c23dcc0e88567004213b4a2c802704263da400d81b303620e841d5816f022a1a1c20d87a11452500433d907080433dcc0e8806109da022c93f8f730042009c9ea821302963da49a493c3003606cc0d8822302de1a1c2ca8a4481173dcc030821303a202ec010839b1ee60184013821303a24f0c0d883a523ae0c143e19131008d008e97783568043018481880231fba3e6c2d783a10041008e7b4814520620184010922303a206cc0d884ed00461624103837507e208fc0f8402380c24f548188021269204740309031004207442768027068a05bc00d945900c6008c20d93d5268e12ac2778a0b159a239456b40238d0e008a030c06103a63da403083770ae201840b78fab0182139401393d502f204f40454179868a050437d933d08cd030603085110a2612ac35681d3028e03043db875f00260d749f3814b0ae241241d483b68183144c03086cf27aa07440a28147090a0ddc0d4408b8a2a1444148842d23e60bf2030c84301e61454289808b01823dcc0c094a10d9e020c03040c1a7aa144c01380990b2a090c217896d080e13d40a081e503c6541c0bc408ba7aa144c01386d10de2022c0608099048610bc4b6840709ea078c0a0864f2a0e165439940c18a2a14441488f6902de15c42168fd10776487c151408b89ca1bc436893d50a26009c1b5808b02f60df43c28099048610bc4b6840709ea078c0a0864f0e66216c3a380c082f713a42898027022a0a4410183b8822b02644b6840702820332045c4e5004e022c3c2859481172d3c1d5839d09d2400c1d5839d0116062a05dc2030acd029605281851d5102960cf818d1c110186009875e804f19a40f78f69022a15c40ed94591ee6009c28a85110c3e188c01d94270d9e18048778805055a17141fc80128077020c14b40279ee607bc08a8fab1ed215c430f816f27aa009c56d893b1286091c0b08046804f3dcc0f781151f563da42b885150a2205bc30f81db27aa1554267821113c24d7403087d1043e009c71e8cff1c6e385c70481fb14da00ec4cf831e80c3187c4f0935d064e02ec3e8821f075207ec44b8061014a21ac6f6819f1bb5029601c876702f63d44052935b1e7905ee0cf817a84233dcc08a8fab1ed215c40b7889a822b07bc7b4816f1ee6076ca2c93d50956155426784ef09da05cc9a393492786084400d895f00721034013809d0f82250c4af81dd12e2045425f80030b6e083447d42118c3e188c334942715ad07be7b981db28b219a49ea84ab03de4d241088acd141613bc2768f6902de4f0c9a393fb15ae08549e188fb1542086c336806e8437378c79984bf1e990856001877b1eb637bc25f8f3e842307bc101c5711ed107be7b993d504263eac0f7816f0b46261a0f7c1db27aa07bc99e829683df3dcc1098fab03b6516414b81e50cd207bc14384630f06226c118836904e907be33494330f2e4e5c2c941db8956074429a41d58b5e0e847cd41d386ee16ba0e8c8612412084a0e1cff10061070629885790cf611aa0dfc427153d005e00b8e7e83130e3c1c48a9682d73f4c113403d807a147a038c8430cc65374079807108d620bc41d415783de0a3a033c66700cd05561bd804682a347d41824123824604f40e182ed0c2e028209ec2bb03860b340918a2906ce1a1c0028fab060a4d2c21f880509d60cc209ac337066a0102091c2cd046a0d9c09187fd1ff20754061847323e1049e0b98f6882470cdc0a581270476127c1af83370b12048c095859a824f0b341b383370b1204ac33b82fc8237117c276410d82ae166a081c4310d0d03c6977815080c704c403140d98d5a03cc1a74075a7aa01d205fc84f10ba445a03ac5490c824a545628fe30b0a120c22b93e700fe037c1ec868508524d8411c92fa80df006c04e40658c3e1202031c06500c64d243ca80bf05ee01d403783490c8a24b42bb407580ca018c3ca934900de1062031c07500ca53d41d583a501e2018c430916f02020eac04ac01b000d01ee4a1895302d6011a03ac06507561a3c031867a80cb036434780d900de0d241d583a50036019403d938f00e901ee00d83a5012a0a3c7cd807b0205025606c80bf012a01bc1a483ab003612941a185f12549019606c80bf012a11441d2810d061606fc032813c821b0eac1d28f9b00360434023828f00f7165c03d85f8821b0e948b780f180de0d0a04ac0d9021a01bc1d58a6f003602541d583a51f36011c60980f080eb1cdc03a40f1a262250c0aa86b6812b02fc1078419012a0064078815c821b036453783ab003604343438f210806086c8ea410d81b229bc22a866481b301bc1a183ab00c60e9400d8c13020623648e187370b2e0d5a037c0d90756011c10a821b00de0eac1d283170036))) (q (q (ReplayFast.packedGroup 6 0x600083ab207e44b41fb80aa808b01540708045024a06d405c808500a602447928d97032a39d2042c045024a06d405c903f225a23fc97780e1010a028c08480a10f3e156c144410981460e94074c81d0a69028e7b98112810b011497780e10f35011602280a31ee614d407084b3091e152c81f801b0382112c22782330d0a119a022c0a30a6a152c074801b0172191404280448147015405140e981c2014c02a814b14de2232070c3a1075605dc08481b5095204947b98535103a075407480a101c21a3c1e0816d8a9e15442b441099ee601b40849413017205dc1d583a10e7214d440e80e10141036e06d853481c31e8c070816d04b9014e7b985350a9606a402941c1846625920d4c01b01721a3c32288d900890216313868f07422592022c6a70d4218ac04282b50089042e29a84b31ee6042c434417f82fe399a0d1c449016103569e1922301aa14d20c8d36f01b102363438719011906162ea88930a6903ae0c2839f003603ac2ea80a4830b06141cf801b0149061625581850a6906260ef920908fa185a0c2c39f00360ddc26d860682ef044c0058001151105b62a88e7902bb0644724413d8c46187c0f6411380164702087c113021e372a07cc6e31e51002e00580210ae215d49b5853101a605da005c01b0015012e0258571003606cc1d58063026a14440c2800b02ba05c4064c0692692037c56240b382da02ca025c7b50096055425a4077833e26d2025c063000a01dc1d58133232606241d2813d0096210c2d680c880970f348aa912f009503260999193013a1a1c78f8f2b0d66032405a8411041a026471a80392326027407c87951146349209ec09d000a1a1c93f813d1e3e3cac35980c9016a104410680991122225471a80f9054104f6002830322aa3f6c16684e10cf64e5203bc1a3075604cc8c983a5027a068c09981a900ee0cfc29441a9892223d20d1c133036a0ce49954189884e04cc387852882cb0aec0d88aad0d0d055619c8062828f06ac00e41118a9605c2005c377001503ee1b881ca814b029408840a39c8e3d740c98e768137008429240918122357c0cc8d86812306840cb8e62804b1914476809100490126a16885b06de2adc8358f90801b028c00688990092026c3bf8ae8813704fc114864d106a18c44398b8e80932cc40b28aa4801b026c04b80a3001a2a94421804905522c1204dd33901f6026c1b9814681f74ce4051800d154a248c48f829d053619a416c837b0042012413d825301fe390c15e83a51c4a04842b183331c961eb43d887e50f024c2c70b91d11c6e47e4705400d86e200340aa809a8147028c28280fa81472794018863101460b2425386bf142105963c98b0481f728ec15289e481170e7c04e407d800a0322024c08b12da03ec03e809700922eb499c814781820af2024c13714361934318858b009103ee1b8804980922c42045c07d2792025a03ec07d1436022c5888f770351022e03e8a1b0f1e022c42d81a3031101f603e88491f4e0d340a38b1080fb03ec03e8b1081f7059407d809a82cb14fc0b2417d8aa23dfa024c04902fa14c40ea801c82fb01245b780970a62152c0be82b50d6101265b785450092025c37a817d826e286c4b689a31092051e7b589a90a0a2eb2024c13916de04dc50d8147158a074416586d1009205f45d695072339051e0a38b6f026e286c353852b0382230c0eb8bac8383122432c90710382246c04f41d7872225b43c98ac883a31ab42968ac501360b2c1b985df01ce007442981ab140d05f650d86a700922eb42a883910a6a025c296853702de2dbc00e86bf0cf65284235896d0cbe07e45d2413782fa04dc3c78bac826f074409b817c83a30e4c0be41378476199c36282dd0596026c3c6863906e61f9c09b896c82fb2c440be81a99fe22eb20bec6670e4e1c0c2f0817d12da192c2c541a3a29e0dcc04d41898e8e479c5b7408b81162eb20b2c79109d62e7a045d3c5159101f6a4b8b6e80b305944344053957201f2025c3b70cf628ba024c6a9072a401a001ca9702622be4024800315e21af40f38b008093012457b8af50cb2012c49c8aee809704c457c838f00062bc431a85510116125a024caf502622be4024838f278a40a457781e30912079422a81d68093000c578885b0e8e1e4402c853f15dd000e0298af700062bd432c82bb2681000e0d18a4b0d82014c57b813115f20124577818900050126024804a8347014c57b861d02622be40c781e2831314e4580408b8a72000a029c05322b217240c4813115f21ad436f88fd1202063ca2281e30062179457a863129960e6436a808b0ce20a6c09085610be5014e0988af90d6a1b7c525805315ea18c4325845b031304c40c48af880a7014c9e48aee80a7292c0d18af5035221743f1936308fe014c27e82ca8347292c19181a3000506a609893c515f1068e2aa813115f21ad436f85390996477c1c687030061063ea229159110600c2025c2cb00061284001804b0d7e15140c78af880971afc15586e722b6292c7dd803122de44741be8a970096078a0c7cb01152d06160c281b30f9d061625485fb0ae206120c5ce791c92063c6cd4185825647d429741818672052a0bfcdf9033e39e20bdc19d082905e63c8949117390536112834e827b08ac05b81ea81d70d4c0bf818d03323942028c09b00a204c409e40518136) (ReplayFast.packedGroup 6 0x1dac02f84dd1092141c05a877500924b0205dc12d13cd00c602380eb1cf200440d680970176018c1d094f502ee14fc0d68f031bda3ca47ac85a1041600a40188265025a18c402f84dd0376141c05a8929258100c6018867b04da366a05dc3e70021025e0378e7e80bf082c29f81ad0c621dac26e884910a602d423b87750ee201240ba88ab00520e2c9604049807200dc0d2401181423d0402f80970d82004416380490c6e04fc2538613170617b2008cb1d0176216c3a394af002102ee7b38a9c812f29444c08a8080bf1c2402f8843012e2944540813f1f860e240f28a7b0db6193c814853d1f15025e02f88430e123f0c8a6809710922c747b581e503c618dc8144097827e210c8a688491f4e423405d8ad480bf1c2417f809700be45344248fa702c6079c5844163a29a21247d38553163a423456a4097812e29445388a430b3a004204bc2ff0e12453442787a703f62c2404b82650385025e0188f41153a209c0b1809683f745344248fa705f242349e5837d1fce27720f3d08d1581062603a81e682cb19a40c4400782ca001a000c669000101060208006805f19a401741f98cd20d6a091c123000d040e081800683e34f2400341c98392001a007c00f000d07be15d800683db19a411b41bd837a001a0f5ca91000d07865cc800683b719a4a1841d7943e001a0e8c8c1000d073e33485bc839b19a440441cb8fd6001a0e3cff9000d0706183800683733fa400341b78cd24e220d4c66911c9063e22a800682f7110400341798cd206e20b9c42b000d05a692e8006828f401400341438f86001a0a0d4bd000d04be33493fa825b1c0c0034127a7de001a08ed0f3000d045e2468006822b1d5400340ff8cd2182207ec65b000d03ee32c800681c7195c00340c58c7e001a05fc63d000d02be334849c813319a4305406b8cd2180202ec489000d013e3438006807f28ec7b481e50a6e28d41ee8a12805f04cc017401d8966071a00bc19f02f5001e027896d002e02640038b6d003a090c581933906fa44745c28ff1139606dc057836f0b920784535915916fd007600383450282007400b8b6d009e25b435a80990a0a2e3407f838f1ece217442d87a70e8e095c1e78a6b00ba453c1ba854909d6506434882531c8e2dfc09c90e702d2169200ec0070022005c5b68099003a2c0c1c0803e803b001c00b8b6d009e00444b6854f003a214c29f87491ee9013e7a080170132001c02780ff171a06142a98e48809f005c0038b6c807f0454a5340178132005c010800700222e349e2885b0e8e00747bb8b02803b001c29f914d0f2229ac2758b7e802f3d04a4091492062001c58186ef1f6e283c1bf82291ed214dc2f64007800e04fc00e81ad007e005c003834501f6007429c86bf06e2013c0718ae7085e423419c87bf06f62154180872503b226c2027c00706e2007429c817509621db201fc017000e03ec00e853915262b940d6813f0189005e00e8f77000f02640a08007003a25b410083e6800f049c07d801d0a721afc0a08007002e4f1436f80bf10b63ffc3a3812f009d005e00e8539175606b408e400781f6007425586eb0d5a001c00b8ae5003a06b429c86bf0e42214c3b88474802f406c9e240078dd612ac35680fb003a14e435f8007002e472c8a940178c720dcc530400786d61bac25586ad046a042427f8439025a191436282350dd612ac00e822d1ee601ac8218145200e1d7c291808901fa0fcc1fa845d050e4f8c46c8007140a0814489875d0126073c01f86050922045c465840d0ea6005a096c2e900d70b5437584ab10b2410c07e806a824f03ec00e85390aaa1afc59785950aa24f1436f885b22f61d1c31a91e7164244c40c7861d246d03ee07d8f4112d903ee42180fb039a050207dc5050132007429c86d929122c3c07f81ad235101261c48048803b053c07d83450282049c00e86bf025a128436e81430a8a02641c7917b0d3618d416283b11455050e0a780fb068a050400e839301320e3c794412d829e03ec1a28141003a468c09640fb829e007404c854501f602640a785950286151400e81270d7e05040188b0f09421b7c34d917b227618d4a228b20824f049c114814f003a0e444434127829e00740a18141024e2c3c8cc885b0e8e013a096c143009f151435f8179295e013a093c1730a8a053c00e81430282194c0a3812680eb152403a812c828f04e404c85d501fe3dec0a38e4482e7053c00e8391064a216c3a38127252a51940e98af4829f3fc42828070803b050c5d58127029e0d140a08173059a15148a783751472026412985af20820e2c07f8e47003a14ac71883a5278606420b9c14f1526039c2a281431756128409386bf01321b94162860f0fda131c27b8026829f050c5d58b2f0b3a0262070c0e10775050e0108127824e0dc456888192119049e58c81410a8a028435f837715a204245118127000a0b3427582f317622e5431a838b1d321b948bd8bbe824f08d453e84ff21c904261bb83ca81c302240a540ab8b120e6a051c513024d0246289817281130e7c00d8089029e024412888468113006c1cf808904263eac10485fd0a922b6a044c32705760e7c1d1801b0146005410485fd028602ac9048617014217549048719011216d427140ab80360a5a051c01b064e4bbc14b4091850a4bea042cfab0c2d014e0a580eb0771)) (q (ReplayFast.packedGroup 6 0x4bbc02083a10f35010601f92ef00821a3c1e0404180be00ea01fc03b02ba3ca408583a1008e062c01d81590d1e34da01dc03b02160114010817f01b64a0a01dc10b074a0e840ea800101aa0a0201bc3a50742041201ac05301120bf2007c00d029500261539396800700d4006808900121a3c00e823501c2003c001859a801f003c00e800d01c2412401a8393206a03da01ac01d001a003c7cd8109057209d4303401d801a025200bc5d329ea0bf200ac1ff05b500460f48212801f50641bc914f046a3f6c044814502d6003c07b8297016e0022007d419028a08d41bc8fdb074a488c415400d86f60ddc000400b874a21a41ce941b0029000e90390208003000c005800100e21a0a000c00300021ca41cd400b802e03040004003825a005c00780030f5e02e481f912d086a00d400083a100360fb2001c001000601c41cd4003802e00041d080470002005c007839700c6002c38c85c906fa1c24341858710be1fa492b87110005002e0008017001e0e8400d837d001653d403181ab008e0274384800d04ca0e5c34188610aa2192c724880b26d23c0c6f6810f02fa082c014847913c50036007801700020e8402387090036027481f912d06fa002ca7a8063035619ec2fc800d0c9a01c4341855126d2099c0be84710061003e00080170742006c005800f0cf600442a4816f26920fb2008c001002e0e8400594f502e2005c064800a801f005c000800b001e034c00d83a1133a462412c94b100c9003e00b801b0016005c2a4934902de0004a7a83d1074206c41188143007601ea003c3a1036206cc010800700f609cc12c40018016005c03183d1003600dc0bb801d0a6e00042a4816f2692003c09682312802004408f84db0bc205e4024401183661e5a007d339036606c400d94f50356004400790730081003e1b58139019e0c5401f80e702ea1dcc42a804d175e003c24983d2809b250c027401182ee004201fca13070a2c1a008c67b2672006ca7a806310c2008418181fd04c204640148f290022157c458819d1c2238bc09d8e188023004401f8ab30aa62afa01fc0e700a228f4306818e8023271c07389d8800300040058017003a152c388867b267244b400d83d101520042000c00b284600741e8801700c600dc2a587110cf60004984912d207e23fc0638141267205dc00d85e3141607940fb81a901fe0c0c51781ed1e5500060a093390e2240fc89681770036119c23586270cbe0cac00081f301fe02840468551007d01264af808d033e010201fca2f007d00e633d8303008200c60eb846b0cbe03fa008c00b002e00dc1b5801b027200c400885510a9e28bc50e401d802e012402a8049002e00dc0bb801b001653d406985770072013400e8069023d013699c801d00d20c0c05940418d66013a007c0c5001e0102024c0170016034c52980399ed223e201bc049002f024400580370112005c01c82088077236412c9427259500e600b800b07a203b403994950431005e01d80390122005c0058297002204c40b28711073500e6030804d0016136c01c83e5030e21b201cc00b009a005c030803b0122261c1ce84db112e0b7c0458e091a2202b401c809b10f6117c0d181cd012e099474983c71d55026e00b809b007600f401d809e81370134030898701220e74005950f01be037401d80eb00c2005c026809b0d02025c04fc6170021025e21280968137226c38c8423012f02f40d180ae8123181c00584db014900ee030804d007605bc4c3406d803a543a01dc061002e013401d82ed0a3a04a403680a501ee0a5c0448231051a226ca1381da8077002c026801700c2508c176857d0a56025c44d809b01221a0498d803b0025026e026801700c20bb404b889b037e026a04bc00b054e02241574061a5b6002a00bc01703de002c06280d70fb640d41dc80e301fa0e6a00bc1ef018a013400580970ba60e74096809f048201840af8183002e139a030c061002e10ea030c06105c9027e0418117013d025e0f783b9052e020606280b101f6049a026c00b006f2bec1e24017802e06340d08d468017042c0058047006e01341d080811ac606646c54081832e06847334037809a14c403181ab0016025c72c8e5d1ac200dc00d817701023954738819b04da082c0538df7053e170c09287991b5a083c01482f11cd9025e0058047009a0e8402fcf29032a366a026c04d0172031409681c8809b018c29880b904e2013434787190016011c1d0806f01aa0f041ab81530a1206640cf81211b5e340c6fc8029015a049410784930f92103c07a8e53042e48ac0fa404d8d1e002c02383a1017201340da831d024a0f043498356809b002c023806f00360e8429880b904e2018c2aa8573036203540ee83c106ae054c3e4850901ca0664090840f1b5e340c01480f51ca6073c2108e6b1cd2134c026404980c6052a005c10b00c6002c1b580450362050c0a585350d4e04541cd4045808a042a005c10b008a006c1b5800b01e614d435086a7096612ac3d4823300be1a3c29880490ae6255202fc5350d4e4b7c12c88d90a62509c2b9830b00f607e4035400b8016018c07440498a6a1a9c25586a10f5211c400d809d034e19b4293869880070dc4001403180220f9c02380110062018ca7a8177074203ac7bb853f035a025c6f68f291e063d640148119070a0e0410580bb0c62) (q (ReplayFast.packedGroup 6 0x4003800f003205ea007c02310c200040a4801301be03440c883a5004100260028003001e008c004839b000229e40de400f8006008c00480d12a1e4bbc37e40098046000c00280090736078407e800f00fe19fc06181b8801f00341044009814a008c81a80530046175481a8003000a0e6c0f080fd0055000e0018005004600241aa812306be001c01a81ef002e02040e390350682005401180052726040c049854a8017072c1cd4005800e002c008800480174ce4002c005001640fc896801b003a000400783ab074205dc011886128460f4401080830172053400f80490f2e16e407f401f800a003c011800b003a0e84430802101a614dc0bb836b014206ac238811b02da2a62007c00b003a000481f802310c2508c007801300420e6c1d2801f036e11243ab806708d9007e430801e80270074000808301720c7400994b30609007e01094550735003e005801d00462184002801b225a40fc06980210736007c02a800e803f002c81f8711036d003e000803114a60264a63839a801700140018023000a028400781ad1d52153c0129393004e007c0148297014a046c04b800b0ec204da014c005001e02840d68025004e059480c844900cd007e7d5801e804b009474f402790f6016430385d510860e6a00fc005007a0822007c00f02ce003c0208a7f130e0a5c05280d11191003e020868f001e181c2348296801f010400280270bf90016006800f01c2003c00283390b86174c086400f800a04ac896801d000200a400780ef003e07d48b286e9011d00a60958fd90dce1a2a007c005063a006c00e80290736249c0329188800b003c0aa814b001e007400081550602076418286a9000a3d0481f80ab0d861564017807900ae0442014c1550295003e007854b0bf9003e42385fd008e003c01493930a5600b2014c00100120d7c0448964801f011c2fe800f0066211c2959381005100ce224844f11dd00a619c83050052064406e94db15f61cc442c845d11dd00b60708339000200241ae80890e0a00b200ac015048100b649d8161128500ae011800101ae077c26d87db00e601940f281c4804b152c007c025001e11c4022852b0056028430b80850a3e450c995802d00fa1e5c27292e30d5a00a401e8053007e0e6a016c00111ea00d2015c02b004a11c40168009000100b60228001005a40d401a402d808a0d541ae852b01c202243828351009d00ae012800d009900a60c8807f01062692012c02d001e00941d0801d0002044c0229423278600dc1ff855900fe0284023816d00650096012802d001e0074050816d237a000416c903f225a044c00d8471008a202c9e18043075600e401f847708f201bc06580cd1eb237b410580290055010e02293c3003a508c050816d237a000400d804b08da29bc021404b808a0f44043807f010601440804025803a000400d8155008a508c29593c3001a064400c8024805b11c4007802c807f02fc0a3402d89560074000903f225a006c01f804b008a4f0c43091d7282200dc1828135028202e4016404b895603ac1d083ab225a40fc00e800122c601144308acd009203fc0a0403f82ee04cc81f801d0002012c03c839a801f11c49bf9211001e00ec13d873b0a0a14d4a1180830002004c01f80051f8e1b9c1fe80a1207e185a007c5050dde3dcc2558083007d0026001800f001200341db40099f36002402990350df900260048f9a809705dc025400f82aa003a028c07f0106014489682948093012402740518dfa4bbc184404d86720382018c811009d009e0018a78804303e41ea8d8b033a38d2003c14f000d0046282839700e1001e0038021004e008c00893c3009a0e940558050805b00c4016404d809a07c40108007004e00440d9802311f2006c33d807508d627843cb865f00b604bc035802c80b70014028c003000101360108007004e004401188f90cf605bc0c48a52800f00840c2800728aa3ea414b816f090e4f9c29683fd0d5e1a9c026801b02ae06ba026c487072606bc1d082fb0001001e01081f10046009c041868f009a0c9c1c9800107a2508ca87806d029a0344a1986f3000e16e444d404d804e07c40108185014a008c04186670226006c0d8804d02de14aca198051007e1bcc2dc802c80a3006c089914f00b6018c2e38048809b008c04193e701a615dc3c483db027a1192016c95f00ee1aca013c023009a00b428d851d004e11ea026c02d0a3a009c051800123560034026402d8426009e02e802702de121c245802d0a59009e01380010042008c02e942307a2014405c80830f2e0534374934d1fc1014601380010042008c9e1805d00a2508c235862703020b9c1d58718804f009c02ec513022501461d08558809b146c28e80e1067e1c1c38684650afa14ac33e835d076e09f437e404b8096052a020c0f1061a056a01dc0e300761cd43548505267201040d883a1074a008c0a88000808300ec0f7911d023a05a407182130382243402e81ea8077008c0e8811d014200ec0718041009a05cc08a83970d5200dc02c8616806f0e841d293c3006d013683d8114808305a42ea403f81b2000201dc0e320a2047428f4037860a0002011c10b03a6000401180370216008c1d0803b007e064c0cb8d57008e1a3c0ac8cfe804700ec01f81990326010434780231c69010601d803f0332041a01fc10b007e) (ReplayFast.packedGroup 1 0x4001801d0003001401d8009000a07bc0118861284600ec0068001000e4f0c007804b010e002a000c02326920034002942303de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32834 : (runProg 6 (evenMask 217) (s32834,get4 s32834 0) p32834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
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
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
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
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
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
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h91 h96 h103 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1977 103)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have good : Claims4 f s32834 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z978 4),Z5253,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,Z7194,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z207 65),(R Z4216 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5402,Z1161,Z1161⟩,⟨(R u103 Z2057 103),Z6414,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2907 u128 128),(R (R Z7433 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z517,Z4375,Z517,Z517⟩,⟨Z1335,(R Z5546 u106 106),Z1335,Z1335⟩,⟨Z2254,(R Z6776 u111 111),Z2254,Z2254⟩,⟨(R Z3078 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4619,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1565 15),(R Z5776 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2506 u128 128),(R Z6998 u111 111),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5293,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z6182,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z7239,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,(R Z4253 u91 91),Z334,Z334⟩,⟨(R Z1207 u32 32),(R Z5426 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R Z7480 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4410,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5573,Z1394,Z1394⟩,⟨(R Z2290 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7787,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4690,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1635 96),Z5806,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2608,Z7042,Z2608,Z2608⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5318 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,Z6250,Z1950,Z1950⟩,⟨(R u117 Z2785 117),(R Z7284 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4303,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R Z5474 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2154,(R Z6642 u111 111),Z2154,Z2154⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7578,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u14 Z605 14),Z4501,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1439 96),Z5673,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u62 Z2365 62),Z6892,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3321,(R (R Z7822 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),Z4725,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),Z5851,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,Z7086,Z2661,Z2661⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1127 86),Z5359,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u103 Z2013 103),(R Z6338 u111 111),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2845 117),Z7365,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z436,(R Z4346 u91 91),Z436,Z436⟩,⟨Z1299,(R Z5500 u91 91),Z1299,Z1299⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4578 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1495 u125 125),Z5702,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2465,(R Z6929 u111 111),Z2465,Z2465⟩,⟨Z3422,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z926,(R Z5217 u91 91),Z926,Z926⟩,⟨(R Z1763 u106 106),Z5978,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,(R (R Z7157 u64 64) u128 128),Z2680,Z2680⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5270 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z6126,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,(R (R Z7201 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z225 u101 101),Z4232,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1169,Z5407,Z1169,Z1169⟩,⟨(R u103 Z2064 103),Z6450,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2911 u128 128),Z7449,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4388,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1339,Z5552,Z1339,Z1339⟩,⟨Z2264,Z6784,Z2264,Z2264⟩,⟨Z3092,(R (R Z7740 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z713 15),Z4658,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),(R Z5782 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7006 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5298,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1893 u39 39) u45 45),Z6206,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,⟨(R u117 Z2748 117),(R Z7254 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4259,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1211 86),(R (R Z5444 u91 91) u106 106),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2105 u45 45),Z6550,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z2938 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4419,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,Z5578,Z1409,Z1409⟩,⟨(R Z2294 u106 106),(R (R Z6862 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3211,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z730 15),Z4697,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1643 96),Z5811,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2613,(R Z7050 u111 111),Z2613,Z2613⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3873,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1113 86),(R Z5326 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1964,Z6286,Z1964,Z1964⟩,⟨(R u53 Z2807 53),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4311,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5478 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R (R Z6670 u64 64) u128 128),Z2160,Z2160⟩,⟨(R u121 Z2974 121),Z7588,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4512,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1469 u61 61),Z5677,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2376 109),Z6904,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3337,(R (R Z7832 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z864,Z5194,Z864,Z864⟩,⟨(R Z1706 u101 101),Z5859,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2666,Z7123,Z2666,Z2666⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3926,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,(R Z5375 u106 106),Z1134,Z1134⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6354,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2859,(R (R Z7376 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z464,(R Z4354 u91 91),Z464,Z464⟩,⟨Z1311,(R Z5507 u91 91),Z1311,Z1311⟩,⟨Z2225,Z6733,Z2225,Z2225⟩,⟨(R u121 Z3027 121),(R Z7679 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4588 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1499 u125 125),(R Z5755 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2477 u64 64),Z6937,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3428⟩,⟨⟨Z938,Z5223,Z938,Z938⟩,⟨Z1779,Z6006,Z1779,Z1779⟩,⟨Z2695,(R Z7167 u111 111),Z2695,Z2695⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5274 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z7218,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4237,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1177,Z5412,Z1177,Z1177⟩,⟨Z2068,Z6470,Z2068,Z2068⟩,⟨(R u57 Z2920 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4396,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,Z5556,Z1347,Z1347⟩,⟨Z2273,(R (R Z6792 u64 64) u128 128),Z2273,Z2273⟩,⟨(R Z3099 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4670,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),Z5796,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2560,(R (R Z7026 u64 64) u128 128),Z2560,Z2560⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5303,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1931,(R Z6221 u111 111),Z1931,Z1931⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7262 u111 111),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4274 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R Z5453 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6594,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7530 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z589 68),Z4480,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),Z5585,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R Z6877 u64 64) u128 128),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7806,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4706,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1653 96),Z5839,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2637,Z7071,Z2637,Z2637⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1118 86),Z5333,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1971 u101 101),Z6306,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u53 Z2819 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4321 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5490 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,(R (R Z6686 u64 64) u128 128),Z2191,Z2191⟩,⟨Z2999,(R (R Z7622 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z656 14),(R Z4564 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1473 u61 61),Z5692,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u15 Z2411 15),Z6910,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3352,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u86 Z895 86),Z5205,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1729,Z5867,Z1729,Z1729⟩,⟨Z2671,Z7133,Z2671,Z2671⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4190,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,Z5383,Z1151,Z1151⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R Z7389 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4358 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,Z5526,Z1316,Z1316⟩,⟨Z2239,Z6742,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R (R Z7687 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4597,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5760 u106 106),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2493,(R (R Z6945 u64 64) u128 128),Z2493,Z2493⟩,Z3456⟩,⟨⟨(R Z964 u91 91),Z5229,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1793,(R (R Z6026 u64 64) u128 128),Z1793,Z1793⟩,⟨Z2700,Z7173,Z2700,Z2700⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5281,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z7229,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4242,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1182,(R (R Z5421 u91 91) u106 106),Z1182,Z1182⟩,⟨Z2073,Z6494,Z2073,Z2073⟩,⟨(R u57 Z2928 57),Z7472,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4404,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,Z5568,Z1358,Z1358⟩,⟨Z2278,(R (R Z6838 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3103 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z721 15),Z4678,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1594,Z5801,Z1594,Z1594⟩,⟨Z2585,(R (R Z7033 u64 64) u128 128),Z2585,Z2585⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z5309,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6234,Z1945,Z1945⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7274,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z365 68),Z4294,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z5468 u91 91) u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2147,(R (R Z6626 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u57 Z2949 57),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨(R u96 Z1433 96),(R Z5667 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u62 Z2360 62),(R (R Z6883 u64 64) u128 128),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7812 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4717,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5844,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2647,Z7077,Z2647,Z2647⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1123 86),Z5339,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1975 u101 101),Z6322,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7350 u111 111),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4333 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5495 u91 91),Z1288,Z1288⟩,⟨Z2207,(R (R Z6709 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u57 Z3003 57),Z7641,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4570 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1481,Z5697,Z1481,Z1481⟩,⟨Z2458,Z6917,Z2458,Z2458⟩,⟨Z3359,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5212 u91 91) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1750,Z5962,Z1750,Z1750⟩,⟨Z2675,(R Z7142 u111 111),Z2675,Z2675⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4205,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5397,Z1156,Z1156⟩,⟨Z2050,(R (R Z6398 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2897,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z499 15),(R Z4367 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1329,Z5531,Z1329,Z1329⟩,⟨Z2243,Z6749,Z2243,Z2243⟩,⟨(R Z3073 u64 64),(R Z7702 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z677 14),Z4606,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u86 Z1531 86),(R Z5771 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2502 u111 111),(R (R Z6981 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3463⟩,⟨⟨(R Z969 u91 91),Z5234,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,Z6078,Z1805,Z1805⟩,⟨Z2706,(R (R Z7187 u64 64) u128 128),Z2706,Z2706⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z5254,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2714,Z7195,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z212 65),Z4219,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,Z5403,Z1162,Z1162⟩,⟨(R u103 Z2058 103),Z6426,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2908,Z7439,Z2908,Z2908⟩⟩,⟨⟨Z523,Z4376,Z523,Z523⟩,⟨Z1336,(R Z5547 u106 106),Z1336,Z1336⟩,⟨Z2256,(R (R Z6778 u64 64) u128 128),Z2256,Z2256⟩,⟨Z3086,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z710 15),Z4620,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,(R Z5778 u106 106),Z1566,Z1566⟩,⟨Z2507,(R (R Z7000 u64 64) u128 128),Z2507,Z2507⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5294,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),Z6186,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z7242,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4254 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5427 u91 91),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2091 57),Z6534,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2934 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4411,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,Z5574,Z1398,Z1398⟩,⟨(R Z2291 u106 106),(R Z6853 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7790 u64 64) u128 128),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z726 15),Z4692,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1637 96),Z5807,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2609,Z7043,Z2609,Z2609⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1103 86),(R Z5320 u91 91),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1961,Z6254,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7286 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4304,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R Z5475 u91 91),Z1235,Z1235⟩,⟨Z2157,Z6654,Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z7582,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4509,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R Z1444 u91 91),Z5674,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u14 Z2366 14),(R Z6898 u111 111),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3325,Z7823,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),Z4726,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5853,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R (R Z7094 u64 64) u128 128),Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1128 86),Z5360,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u103 Z2022 103),Z6342,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7366,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z440,(R Z4349 u91 91),Z440,Z440⟩,⟨Z1300,(R Z5502 u91 91),Z1300,Z1300⟩,⟨Z2219,Z6722,Z2219,Z2219⟩,⟨(R u57 Z3014 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4585 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1496 u125 125),Z5704,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2467,(R (R Z6931 u64 64) u128 128),Z2467,Z2467⟩,Z3424⟩,⟨⟨Z930,(R Z5218 u91 91),Z930,Z930⟩,⟨(R Z1764 u106 106),Z5986,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2681,(R (R Z7162 u64 64) u128 128),Z2681,Z2681⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5271 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6130,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2718,(R (R Z7214 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z228,Z4233,Z228,Z228⟩,⟨Z1172,Z5408,Z1172,Z1172⟩,⟨(R u103 Z2065 103),Z6454,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2914 57),(R Z7450 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4393,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1340,Z5553,Z1340,Z1340⟩,⟨Z2266,Z6787,Z2266,Z2266⟩,⟨Z3093,(R (R Z7747 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z714 15),Z4660,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),(R Z5783 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7008 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3830,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),Z5299,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R Z7256 u64 64) u128 128),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u4 Z345 4),Z4265,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1212 86),(R Z5445 u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6562,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2942 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4473 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1410,Z5580,Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6865,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7796 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2623,(R (R Z7052 u64 64) u128 128),Z2623,Z2623⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3874,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1114 86),Z5328,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1965,Z6294,Z1965,Z1965⟩,⟨(R u53 Z2808 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R Z4313 u91 91),Z387,Z387⟩,⟨(R u57 Z1250 57),(R Z5480 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2161,Z6674,Z2161,Z2161⟩,⟨(R u121 Z2976 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4553 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1470 u61 61),Z5679,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6907,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩,⟨⟨Z873,(R Z5198 u106 106),Z873,Z873⟩,⟨Z1712,Z5861,Z1712,Z1712⟩,⟨Z2667,(R Z7125 u111 111),Z2667,Z2667⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3934 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R Z5378 u106 106),Z1135,Z1135⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),Z6358,(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨Z2869,(R (R Z7382 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z469,(R Z4355 u91 91),Z469,Z469⟩,⟨Z1312,(R Z5522 u106 106),Z1312,Z1312⟩,⟨(R Z2236 u111 111),Z6738,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3028 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4593,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1500,(R Z5756 u106 106),Z1500,Z1500⟩,⟨(R Z2478 u64 64),Z6938,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3430⟩,⟨⟨Z941,(R Z5225 u106 106),Z941,Z941⟩,⟨(R Z1787 u39 39),Z6014,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2697,(R (R Z7169 u64 64) u128 128),Z2697,Z2697⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5276 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6154,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z7221,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 Z270 86),Z4238,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1178,Z5414,Z1178,Z1178⟩,⟨Z2070,Z6474,Z2070,Z2070⟩,⟨(R u57 Z2921 57),Z7461,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4397,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z5558,Z1349,Z1349⟩,⟨Z2274,Z6802,Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R Z7763 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4672,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1581 96),Z5797,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,(R Z7028 u111 111),Z2576,Z2576⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5304,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1935,(R Z6222 u111 111),Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z7263,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4289,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R (R Z5464 u91 91) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2946,(R (R Z7538 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),Z4488,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R Z5663 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z6879,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨(R Z3237 u61 61),(R (R Z7807 u64 64) u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u96 Z804 96),Z4708,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5840,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2639,Z7072,Z2639,Z2639⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1119 86),Z5335,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1972 u101 101),Z6310,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u53 Z2821 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4322 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5491 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R (R Z6697 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u57 Z3000 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4565 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1475,Z5693,Z1475,Z1475⟩,⟨(R u15 Z2420 15),Z6912,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,(R (R Z7842 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u86 Z897 86),Z5207,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1734,Z5870,Z1734,Z1734⟩,⟨Z2672,(R Z7134 u111 111),Z2672,Z2672⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4194 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,Z5386,Z1153,Z1153⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R (R Z7391 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4359 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,Z5527,Z1325,Z1325⟩,⟨(R Z2240 u111 111),Z6744,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3050 u91 91),Z7688,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z674 14),Z4601,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5768 u106 106),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2495,Z6962,Z2495,Z2495⟩,Z3458⟩,⟨⟨Z966,Z5230,Z966,Z966⟩,⟨(R u103 Z1796 103),Z6042,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2701,Z7179,Z2701,Z2701⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5282,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z6170,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7236,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4249,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1189,(R Z5422 u91 91),Z1189,Z1189⟩,⟨Z2076,Z6498,Z2076,Z2076⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7473 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z561 4),Z4405,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,Z5569,Z1363,Z1363⟩,⟨Z2285,Z6839,Z2285,Z2285⟩,⟨(R Z3104 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4681,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5802,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2598,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2598,Z2598⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z5311,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1946,Z6238,Z1946,Z1946⟩,⟨(R u117 Z2780 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4298,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5469 u91 91) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2149,Z6630,Z2149,Z2149⟩,⟨(R u57 Z2950 57),Z7567,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),Z4493,(R u15 (R u14 Z600 14) 15),(R u15 (R u14 Z600 14) 15)⟩,⟨Z1435,(R Z5668 u106 106),Z1435,Z1435⟩,⟨(R u14 Z2361 14),Z6884,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7814 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4718,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5846,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2648,Z7078,Z2648,Z2648⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1124 86),(R Z5353 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨(R u117 Z2836 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1291,(R Z5496 u91 91),Z1291,Z1291⟩,⟨Z2210,(R (R Z6710 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u57 Z3010 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4573 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1484,Z5698,Z1484,Z1484⟩,⟨Z2459,Z6923,Z2459,Z2459⟩,⟨Z3413,(R (R Z7848 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z914,(R Z5213 u91 91),Z914,Z914⟩,⟨(R Z1760 u106 106),Z5966,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,(R (R Z7144 u64 64) u128 128),Z2677,Z2677⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4206,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1157,Z5398,Z1157,Z1157⟩,⟨(R Z2052 u39 39),Z6402,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2901,(R (R Z7397 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z500 15),(R Z4368 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1330,(R Z5542 u106 106),Z1330,Z1330⟩,⟨Z2245,Z6755,Z2245,Z2245⟩,⟨(R Z3074 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4608,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5773 u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6983,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3465⟩,⟨⟨Z970,(R Z5248 u106 106),Z970,Z970⟩,⟨(R u103 Z1808 103),Z6082,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2707,Z7191,Z2707,Z2707⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z5257,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z7197,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z213 65),Z4220,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,Z5404,Z1163,Z1163⟩,⟨(R u103 Z2059 103),Z6430,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2909 u128 128),(R (R Z7443 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4382 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1337,(R Z5548 u106 106),Z1337,Z1337⟩,⟨Z2258,Z6781,Z2258,Z2258⟩,⟨Z3087,(R (R Z7732 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z711 15),Z4650,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),(R Z5779 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7004,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z5295,Z1018,Z1018⟩,⟨(R u68 Z1863 68),Z6190,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4257,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1209 86),(R Z5428 u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u57 Z2093 57),Z6542,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2936 121),(R Z7483 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4417,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,Z5576,Z1403,Z1403⟩,⟨(R Z2292 u106 106),(R (R Z6855 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7791 u111 111),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z727 15),Z4693,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1638 96),Z5808,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2610,Z7044,Z2610,Z2610⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5323 u91 91),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1962,Z6258,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7287 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4309,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5476 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2158,(R Z6662 u111 111),Z2158,Z2158⟩,⟨(R u57 Z2955 57),Z7586,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4510,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1447,Z5675,Z1447,Z1447⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6900 u64 64) u128 128),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3327,(R (R Z7829 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),Z4727,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R (R Z7117 u64 64) u128 128),Z2663,Z2663⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3906,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,Z5362,Z1129,Z1129⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R Z6346 u64 64) u128 128),(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨(R u117 Z2847 117),(R Z7367 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4350 u91 91),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1302,(R Z5503 u91 91),Z1302,Z1302⟩,⟨Z2223,(R Z6728 u111 111),Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7675 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4586 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1497 u125 125),Z5706,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,Z6934,Z2472,Z2472⟩,Z3425⟩,⟨⟨Z932,(R Z5219 u91 91),Z932,Z932⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2693,(R Z7164 u111 111),Z2693,Z2693⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5272 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z6134,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z7215,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z237 14),Z4234,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1175,Z5409,Z1175,Z1175⟩,⟨(R u103 Z2066 103),Z6462,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2917 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,Z4394,Z546,Z546⟩,⟨Z1343,Z5554,Z1343,Z1343⟩,⟨Z2267,Z6789,Z2267,Z2267⟩,⟨Z3094,(R (R Z7753 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z715 15),Z4662,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1571,(R Z5785 u106 106),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),Z5300,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1925,Z6214,Z1925,Z1925⟩,⟨Z2753,Z7259,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),Z4266,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),(R Z5448 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),(R (R Z6566 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7513,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4474 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5581,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R Z6868 u64 64) u128 128),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4699,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2634,(R Z7065 u111 111),Z2634,Z2634⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3875,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1115 86),(R Z5330 u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1968,Z6298,Z1968,Z1968⟩,⟨(R u53 Z2810 53),Z7298,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4314 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5488 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2162,(R Z6678 u111 111),Z2162,Z2162⟩,⟨(R u121 Z2981 121),Z7599,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4556 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1471 u61 61),Z5687,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2407,Z6908,Z2407,Z2407⟩,⟨Z3341,(R (R Z7836 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z885 u22 22),Z5201,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1724,Z5863,Z1724,Z1724⟩,⟨Z2668,(R (R Z7127 u64 64) u128 128),Z2668,Z2668⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3958,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R Z5379 u106 106),Z1137,Z1137⟩,⟨(R (R u103 Z2028 103) u111 111),Z6362,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2878,(R Z7385 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R Z487 u78 78),(R Z4356 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1313,Z5523,Z1313,Z1313⟩,⟨(R Z2237 u111 111),Z6739,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7684 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z670 14),Z4595,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1506 14),(R Z5757 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2480 u64 64),Z6941,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3451⟩,⟨⟨Z944,Z5226,Z944,Z944⟩,⟨Z1789,(R Z6018 u111 111),Z1789,Z1789⟩,⟨Z2698,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2698,Z2698⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5278,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z7225,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4239,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,Z5416,Z1179,Z1179⟩,⟨Z2071,Z6478,Z2071,Z2071⟩,⟨(R u57 Z2922 57),Z7466,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4398,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1352,Z5566,Z1352,Z1352⟩,⟨Z2275,Z6814,Z2275,Z2275⟩,⟨(R Z3101 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4673,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1583 96),Z5798,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2581,(R (R Z7030 u64 64) u128 128),Z2581,Z2581⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5306,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7264 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z353 4),Z4290,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,(R (R Z5466 u91 91) u106 106),Z1218,Z1218⟩,⟨Z2138,Z6606,Z2138,Z2138⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7560 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z592 68),Z4489,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),(R Z5665 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R Z6880 u64 64) u128 128),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7810,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4710,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5842,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2645,Z7073,Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1121 86),Z5336,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1973 u101 101),Z6314,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R u117 Z2833 117),(R Z7340 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4329 u91 91) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5493 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R (R Z6698 u64 64) u128 128),Z2196,Z2196⟩,⟨(R u57 Z3001 57),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4566 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1476,Z5694,Z1476,Z1476⟩,⟨Z2454,(R Z6914 u111 111),Z2454,Z2454⟩,⟨Z3355,(R Z7843 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u86 Z901 86),(R Z5208 u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2673,(R (R Z7136 u64 64) u128 128),Z2673,Z2673⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4198,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,Z5387,Z1154,Z1154⟩,⟨Z2046,Z6378,Z2046,Z2046⟩,⟨(R Z2885 u64 64),(R Z7392 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4365 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,Z5528,Z1326,Z1326⟩,⟨(R Z2241 u111 111),(R Z6745 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3052,(R (R Z7696 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z675 14),Z4604,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u96 Z1527 96),(R Z5769 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2498,(R Z6968 u111 111),Z2498,Z2498⟩,Z3460⟩,⟨⟨(R Z967 u91 91),Z5231,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1802 103),Z6054,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2703,Z7183,Z2703,Z2703⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5284,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6174,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7237 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u103 Z323 103),Z4250,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1192,(R Z5424 u91 91),Z1192,Z1192⟩,⟨Z2082,Z6510,Z2082,Z2082⟩,⟨(R u121 Z2930 121),(R Z7476 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4406,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,Z5571,Z1364,Z1364⟩,⟨Z2287,Z6844,Z2287,Z2287⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7781 u64 64) u128 128),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4682,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1633 96),Z5803,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2602,(R (R Z7036 u64 64) u128 128),Z2602,Z2602⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5313 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,Z6242,Z1948,Z1948⟩,⟨(R u117 Z2782 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4301,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1224 86),(R (R Z5470 u91 91) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2150,Z6634,Z2150,Z2150⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7576,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4497,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1436,(R Z5669 u106 106),Z1436,Z1436⟩,⟨(R u62 Z2362 62),Z6886,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R (R Z7816 u64 64) u111 111) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z819 1),Z4719,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,Z5847,Z1659,Z1659⟩,⟨Z2649,(R Z7079 u111 111),Z2649,Z2649⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1125 86),Z5354,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2009 103),Z6334,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2843 117),(R Z7359 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4342 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1294,(R Z5498 u91 91),Z1294,Z1294⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,⟨(R u57 Z3011 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4574 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1485,Z5699,Z1485,Z1485⟩,⟨Z2461,Z6927,Z2461,Z2461⟩,⟨Z3415,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z917,(R Z5215 u91 91),Z917,Z917⟩,⟨Z1761,Z5970,Z1761,Z1761⟩,⟨Z2678,(R Z7149 u111 111),Z2678,Z2678⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4213 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,Z5399,Z1158,Z1158⟩,⟨(R Z2053 u39 39),Z6406,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2904,(R (R Z7422 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z506 15),Z4373,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1331,(R Z5544 u106 106),Z1331,Z1331⟩,⟨Z2248,(R Z6761 u111 111),Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4609,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,(R Z5774 u106 106),Z1553,Z1553⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3467⟩,⟨⟨(R u4 Z973 4),Z5249,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R (R Z6098 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2709,Z7192,Z2709,Z2709⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z5268 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6122,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,(R Z7199 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z218 65),Z4230,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,Z5405,Z1165,Z1165⟩,⟨(R u103 Z2061 103),(R (R Z6446 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2910 u128 128),Z7444,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4384 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R Z5550 u106 106),Z1338,Z1338⟩,⟨Z2259,Z6783,Z2259,Z2259⟩,⟨Z3088,(R Z7738 u111 111),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z712 15),Z4652,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1568,(R Z5780 u106 106),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7005,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5297,Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z6194,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z7248,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4258,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5430 u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 Z2099 57),Z6546,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2937 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4418,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,Z5577,Z1404,Z1404⟩,⟨Z2293,Z6859,Z2293,Z2293⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7793 u64 64) u128 128),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u15 Z728 15),Z4694,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1640 96),Z5810,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2611,Z7049,Z2611,Z2611⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3868,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1110 86),(R Z5324 u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1963,Z6270,Z1963,Z1963⟩,⟨Z2806,(R (R Z7289 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z5477 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2159,Z6666,Z2159,Z2159⟩,⟨(R u57 Z2956 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4511,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1450,Z5676,Z1450,Z1450⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6902,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3331,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z859,(R Z5193 u91 91),Z859,Z859⟩,⟨(R u65 Z1700 65),Z5857,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7119,Z2665,Z2665⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3914 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1130,(R Z5373 u106 106),Z1130,Z1130⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z6350,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7369 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4353 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1305,(R Z5505 u91 91),Z1305,Z1305⟩,⟨Z2224,(R (R Z6730 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z3026 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4587 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1498 u125 125),(R Z5754 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2475 u64 64),Z6936,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3427⟩,⟨⟨Z935,(R Z5221 u91 91),Z935,Z935⟩,⟨Z1773,Z6002,Z1773,Z1773⟩,⟨Z2694,(R (R Z7166 u64 64) u128 128),Z2694,Z2694⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5273 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z7217,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4235,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1176,Z5411,Z1176,Z1176⟩,⟨Z2067,Z6466,Z2067,Z2067⟩,⟨(R u57 Z2918 57),(R Z7458 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4395,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,Z5555,Z1346,Z1346⟩,⟨Z2268,(R Z6790 u111 111),Z2268,Z2268⟩,⟨Z3098,(R (R Z7758 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z716 15),Z4664,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),(R Z5787 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1044 u22 22),Z5302,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1929,Z6218,Z1929,Z1929⟩,⟨(R u53 Z2754 53),Z7260,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4273 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,(R Z5450 u91 91),Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z6578,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z7522,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4477,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,Z5583,Z1418,Z1418⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6873 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7803,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4705,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1649 96),Z5838,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2635,(R (R Z7067 u64 64) u128 128),Z2635,Z2635⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1116 86),Z5331,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1970,Z6302,Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R Z7304 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5489 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6682,Z2189,Z2189⟩,⟨(R (R Z2998 u106 106) u126 126),(R (R Z7604 u64 64) u128 128),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4562 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1472 u61 61),Z5690,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u15 Z2408 15),Z6909,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3351,(R (R Z7839 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u86 Z891 86),Z5204,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1726,Z5865,Z1726,Z1726⟩,⟨Z2669,Z7128,Z2669,Z2669⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3970,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5381 u106 106),Z1146,Z1146⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z6366,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R Z2880 u64 64),(R (R Z7387 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4357 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1315,Z5525,Z1315,Z1315⟩,⟨(R Z2238 u111 111),Z6740,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3037 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4596,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u62 Z1507 62),(R Z5758 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2491,(R Z6943 u111 111),Z2491,Z2491⟩,Z3454⟩,⟨⟨Z950,Z5228,Z950,Z950⟩,⟨(R Z1790 u39 39),Z6022,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2699,(R (R Z7172 u64 64) u128 128),Z2699,Z2699⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5279,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z4241,Z281,Z281⟩,⟨Z1180,(R Z5419 u91 91),Z1180,Z1180⟩,⟨Z2072,(R (R Z6490 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u57 Z2927 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4402,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1353,Z5567,Z1353,Z1353⟩,⟨Z2276,(R (R Z6828 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3102,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z720 15),Z4674,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1588 96),Z5799,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2582,(R Z7031 u111 111),Z2582,Z2582⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5307,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1942,(R (R Z6230 u64 64) u128 128),Z1942,Z1942⟩,⟨(R u53 Z2759 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4293,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5467 u91 91) u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2140,Z6622,Z2140,Z2140⟩,⟨(R u57 Z2948 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z595,Z4490,Z595,Z595⟩,⟨(R u96 Z1432 96),(R Z5666 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2348,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2348,Z2348⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z811,Z4712,Z811,Z811⟩,⟨(R (R u96 Z1656 96) u128 128),Z5843,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2646,Z7076,Z2646,Z2646⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1122 86),Z5337,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1974 u101 101),Z6318,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u117 Z2834 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4330 u91 91) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R Z5494 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2198,Z2198⟩,⟨(R u57 Z3002 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4569 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1479,Z5695,Z1479,Z1479⟩,⟨Z2455,(R (R Z6916 u64 64) u128 128),Z2455,Z2455⟩,⟨Z3357,(R (R Z7845 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u86 Z903 86),(R Z5210 u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1744,Z5958,Z1744,Z1744⟩,⟨Z2674,Z7141,Z2674,Z2674⟩,Z3670⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4200,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,Z5389,Z1155,Z1155⟩,⟨Z2047,Z6394,Z2047,Z2047⟩,⟨Z2895,(R (R Z7394 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z493,(R Z4366 u91 91),Z493,Z493⟩,⟨Z1328,Z5529,Z1328,Z1328⟩,⟨Z2242,(R (R Z6747 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3072,Z7699,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z676 14),Z4605,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5770 u106 106),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3462⟩,⟨⟨(R Z968 u91 91),Z5232,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z1803 103),Z6062,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2704,(R Z7185 u111 111),Z2704,Z2704⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5292,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z6178,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z7238,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4252,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5425 u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4409,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1367,Z5572,Z1367,Z1367⟩,⟨(R Z2289 u106 106),(R Z6845 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7786 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4689,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1634 96),Z5804,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2607,Z7038,Z2607,Z2607⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5317 u91 91) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z6246,Z1949,Z1949⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7283,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4302,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2151,Z6638,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z7577 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4498,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1438 96),(R Z5671 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6891,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3317,(R (R Z7817 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5849,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R (R Z7081 u64 64) u128 128),Z2660,Z2660⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1126 86),Z5356,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u103 Z2010 103),(R Z6337 u111 111),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7361 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4345 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R Z5499 u91 91),Z1296,Z1296⟩,⟨Z2215,Z6716,Z2215,Z2215⟩,⟨(R u57 Z3012 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4577 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1487,Z5701,Z1487,Z1487⟩,⟨Z2463,Z6928,Z2463,Z2463⟩,⟨Z3418,(R (R Z7851 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z924,(R Z5216 u91 91),Z924,Z924⟩,⟨(R Z1762 u106 106),Z5974,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,(R (R Z7151 u64 64) u128 128),Z2679,Z2679⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4214 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5400,Z1160,Z1160⟩,⟨(R Z2055 u39 39),Z6410,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2906 u128 128),(R Z7431 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4374,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1332,(R Z5545 u106 106),Z1332,Z1332⟩,⟨Z2252,(R (R Z6763 u64 64) u128 128),Z2252,Z2252⟩,⟨Z3076,(R (R Z7726 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z708 15),Z4617,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1564,(R Z5775 u106 106),Z1564,Z1564⟩,⟨(R (R Z2505 u111 111) u128 128),Z6992,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3488⟩,⟨⟨(R u4 Z976 4),Z5252,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨Z2710,Z7193,Z2710,Z2710⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32834 ok32834)
