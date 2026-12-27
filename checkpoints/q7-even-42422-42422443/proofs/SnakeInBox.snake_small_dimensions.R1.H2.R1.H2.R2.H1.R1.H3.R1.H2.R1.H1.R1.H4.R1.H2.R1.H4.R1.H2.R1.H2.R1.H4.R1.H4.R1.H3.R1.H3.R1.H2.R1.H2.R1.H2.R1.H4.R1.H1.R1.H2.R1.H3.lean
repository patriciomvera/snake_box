import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s19517 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 837765195048108078) (lf 155659) (lf 155659)) (node (lf 1062952877965000868) (lf 8117504219226196017166) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 1540279456911474758) (lf 3440955)) (node (node (lf 9887797105876965343236) (lf 1026932871938015286) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511025036863824265240) (lf 7010483408616565243930) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123709890961617) (lf 3539315)) (node (node (lf 5972893717) (lf 112155958034508) (lf 5972893717) (lf 5972893717)) (node (lf 1441185969377509408) (lf 108863462883376) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 16175177957) (lf 102263507337270)) (node (node (lf 123156108083344) (lf 138546921832550) (lf 123156108083344) (lf 123156108083344)) (lf 100344827939109294114947140) (lf 114852565098911132447113276) (lf 138546787237893))) (node (node (node (lf 7158066364012550996100) (lf 1135002772065714222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 8117288049742616723476) (lf 131403519221903) (lf 131403519221903)) (lf 12765696388194831515674) (lf 3490127)) (node (node (lf 95667109314694) (lf 1026943867054456886) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094124085) (lf 101165807632416) (lf 4094124085) (lf 4094124085)) (lf 107598678076771388835266596) (lf 3473791)) (node (node (lf 12550627475) (lf 1008918475173527628) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 8117450201319434911804) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449927759) (lf 8456159237)) (node (node (lf 1368103) (lf 7231952416195958210572) (lf 1368103) (lf 1368103)) (lf 8707854107422429315212) (lf 3514795) (lf 1026940570734198874))) (node (node (node (lf 1237127) (lf 918833285802065972) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 8560280123490093989908) (lf 11879702673) (lf 11879702673)) (lf 68725987057741) (lf 3391835)) (node (node (lf 11879456909) (lf 918836585410691130) (lf 11879456909) (lf 11879456909)) (node (lf 516155) (lf 8117540257918819696672) (lf 516155) (lf 516155)) (lf 132506789388489) (lf 981880385338818606)) (node (node (lf 10805747853) (lf 138546787434574) (lf 10805747853) (lf 10805747853)) (node (lf 5436416069) (lf 8117540274411494113342) (lf 5436416069) (lf 5436416069)) (lf 132506789224625) (lf 1080966174210916410)) (node (node (lf 3825606697) (lf 5903633721598635327502) (lf 3825606697) (lf 3825606697)) (lf 101553901283135817486237712) (lf 3211535) (lf 125353251881060))) (node (node (node (lf 1646737) (lf 1008905281033994292) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337364) (lf 7231979443291280621590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827034) (lf 3506535)) (node (node (lf 12147957909) (lf 981886981804605498) (lf 12147957909) (lf 12147957909)) (node (lf 12819316910) (lf 7010591501604692099110) (lf 12819316910) (lf 12819316910)) (lf 614443) (lf 98965106835508)) (node (node (lf 4228128795) (lf 9298185953719744233562) (lf 4228128795) (lf 4228128795)) (node (lf 5167996995) (lf 8117540278809540624454) (lf 5167996995) (lf 5167996995)) (lf 7852564533) (lf 1080976069815566412)) (node (node (lf 3959775243) (lf 91268994875406) (lf 3959775243) (lf 3959775243)) (lf 712787) (lf 3162407) (lf 131950321844336)))) (node (node (node (node (lf 1204357) (lf 918829987267182638) (lf 1204357) (lf 1204357)) (node (lf 1062952877964951692) (lf 118756785979406) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 6510288983) (lf 3350935)) (node (node (lf 13758472331) (lf 119852807864374) (lf 13758472331) (lf 13758472331)) (node (lf 1531963) (lf 8117360110635189665818) (lf 1531963) (lf 1531963)) (lf 1013431976714764496) (lf 3219847)) (node (node (lf 10805780631) (lf 1008918473160179788) (lf 10805780631) (lf 10805780631)) (node (lf 13624729795) (lf 14899609648) (lf 13624729795) (lf 13624729795)) (lf 16980484325) (lf 112159246352438)) (node (node (lf 93469629776035) (lf 12751495230) (lf 93469629776035) (lf 93469629776035)) (lf 100344827939109294114897932) (lf 16980345020) (lf 119852807929861))) (node (node (node (lf 303109) (lf 1135006070465806388) (lf 303109) (lf 303109)) (node (lf 8781505959783715651750) (lf 7231862348601457147924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 999920078253801626) (lf 3342673)) (node (node (lf 3288473615) (lf 123153758814262) (lf 3288473615) (lf 3288473615)) (node (lf 12685107381) (lf 7969849211738563002400) (lf 12685107381) (lf 12685107381)) (lf 129757741613220) (lf 102263641554949)) (node (node (lf 14698373275) (lf 112158642585676) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 999913479102660668) (lf 56630687948871) (lf 56630687948871)) (lf 7449731119) (lf 918836587625283642)) (node (node (lf 783718705347707014) (lf 8117423153333391573004) (lf 783718705347707014) (lf 783718705347707014)) (lf 12322920481182758551622) (lf 3211529) (lf 1080983766262743130))) (node (node (node (lf 79791760605869320014184452) (lf 918833288486420532) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686377) (lf 7010456384819777716246) (lf 16174686377) (lf 16174686377)) (lf 15101305051) (lf 3539291)) (node (node (lf 14027202705) (lf 102260353384506) (lf 14027202705) (lf 14027202705)) (node (lf 8523341879) (lf 120957017227296) (lf 8523341879) (lf 8523341879)) (lf 16175145129) (lf 1080959577006932014)) (node (node (lf 14832607393) (lf 1135026961187029078) (lf 14832607393) (lf 14832607393)) (node (lf 13490512069) (lf 120959030493246) (lf 13490512069) (lf 13490512069)) (lf 1085498367919390896) (lf 102263507894330)) (node (node (lf 11879653543) (lf 999881590177972238) (lf 11879653543) (lf 11879653543)) (lf 132505178579145) (lf 3277077) (lf 1135032459349426276))) (node (node (node (lf 7379454317793767374980) (lf 9298239976024551850036) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103366442524836) (lf 7674728322658879438870) (lf 103366442524836) (lf 103366442524836)) (lf 53332555735073) (lf 3457387)) (node (node (lf 5838921751) (lf 9298167921729048674362) (lf 5838921751) (lf 5838921751)) (node (lf 1564846) (lf 7969849215037097885734) (lf 1564846) (lf 1564846)) (lf 1941675) (lf 981883683873701940)) (node (node (lf 1812127759) (lf 1080983765792981082) (lf 1812127759) (lf 1812127759)) (node (lf 14698520779) (lf 14899789894) (lf 14698520779) (lf 14698520779)) (lf 1777849) (lf 112159112544332)) (node (node (lf 1400971) (lf 999902480899211278) (lf 1400971) (lf 1400971)) (lf 6241804309) (lf 3375413) (lf 138547525828732)))) (node (node (node (node (lf 1335431) (lf 1135002771931185198) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 127552879132686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15101272265) (lf 3522881)) (node (node (lf 1171471) (lf 125351037157430) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 104463939911706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1013431976446263456) (lf 3441021)) (node (node (lf 12416393365) (lf 8265123241897275113548) (lf 12416393365) (lf 12416393365)) (node (lf 6778626117) (lf 104465953177656) (lf 6778626117) (lf 6778626117)) (lf 2072813) (lf 6845546501)) (node (node (lf 88255274414891845003001860) (lf 81373255860236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 121510062301381) (lf 1720444884832075838) (lf 131950455947350))) (node (node (node (lf 1351813) (lf 8043618184630142189620) (lf 1351813) (lf 1351813)) (node (lf 8781505959233624260750) (lf 8560117993903508357140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510321755) (lf 3490133)) (node (node (lf 5435957261) (lf 125352782102582) (lf 5435957261) (lf 5435957261)) (node (lf 16980091067) (lf 8117450185926272122912) (lf 16980091067) (lf 16980091067)) (lf 13208364209366475784230) (lf 9060728837)) (node (node (lf 12684894363) (lf 138546787303502) (lf 12684894363) (lf 12684894363)) (node (lf 109964519030918) (lf 120958896275516) (lf 109964519030918) (lf 109964519030918)) (lf 13577312605488510992464) (lf 981886979388424197)) (node (node (lf 1384489) (lf 114358605185036) (lf 1384489) (lf 1384489)) (lf 53331750412365) (lf 3326217) (lf 119855223881733))) (node (node (node (lf 1384583) (lf 98964502855732) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 7010483406417541988374) (lf 3959857203) (lf 3959857203)) (lf 139103322218701) (lf 3490145)) (node (node (lf 1812127763) (lf 102263037739066) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148527) (lf 8117360116132747804708) (lf 34638576148527) (lf 34638576148527)) (lf 1007725) (lf 95666572345390)) (node (node (lf 846764701211852940) (lf 123153758814294) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14027399365) (lf 108864805060676) (lf 14027399365) (lf 14027399365)) (lf 958515) (lf 981896878013235276)) (node (node (lf 12416524453) (lf 8117261024846317568014) (lf 12416524453) (lf 12416524453)) (lf 132506252353737) (lf 3277079) (lf 131948912361477))) (node (node (node (lf 1812062219) (lf 1008908577555300406) (lf 1812062219) (lf 1812062219)) (node (lf 30239992635415) (lf 108861718052886) (lf 30239992635415) (lf 30239992635415)) (lf 1585320401323032608) (lf 3441009)) (node (node (lf 10201784454) (lf 9298185936127558189114) (lf 10201784454) (lf 10201784454)) (node (lf 4228325409) (lf 114360350015526) (lf 4228325409) (lf 4228325409)) (lf 130857723052202) (lf 1080962874132037637)) (node (node (lf 1288063580436119574) (lf 1135030259722010720) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1679437) (lf 120960238452816) (lf 1679437) (lf 1679437)) (lf 1040507) (lf 123154362794062)) (node (node (lf 11879669901) (lf 7969849201842958352398) (lf 11879669901) (lf 11879669901)) (lf 6241853461) (lf 3522869) (lf 918829986595913774)))) (node (node (node (node (lf 1597579) (lf 1008901980888498222) (lf 1597579) (lf 1597579)) (node (lf 97318524477583) (lf 999881590580625428) (lf 97318524477583) (lf 97318524477583)) (lf 12765696388745191374922) (lf 3440973)) (node (node (lf 81605370723237347941498886) (lf 1026940568519524406) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 104466222637210) (lf 91270202834976) (lf 104466222637210) (lf 104466222637210)) (lf 1876069) (lf 3359103)) (node (node (lf 14564139161) (lf 9298140910026889052236) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 120958627840056) (lf 918844288368394372) (lf 918844288368394372)) (lf 8523751535) (lf 138546787041285)) (node (node (lf 15369281699) (lf 6936714439023520940044) (lf 15369281699) (lf 15369281699)) (lf 8707854109071898132676) (lf 3162371) (lf 8456421381))) (node (node (node (lf 188423) (lf 8855274923874838855732) (lf 188423) (lf 188423)) (node (lf 7583703081) (lf 8117450179329202356244) (lf 7583703081) (lf 7583703081)) (lf 8389369947) (lf 3227993)) (node (node (lf 10805715087) (lf 138546921832502) (lf 10805715087) (lf 10805715087)) (node (lf 2072765) (lf 108862389141536) (lf 2072765) (lf 2072765)) (lf 62129454243881) (lf 918829990421299246)) (node (node (lf 14832328853) (lf 1080987063388209230) (lf 14832328853) (lf 14832328853)) (node (lf 4899528773) (lf 999907981678657598) (lf 4899528773) (lf 4899528773)) (lf 13577312604388730732592) (lf 102263507697722)) (node (node (lf 7046766631) (lf 5534689832924518449166) (lf 7046766631) (lf 7046766631)) (lf 62127843418185) (lf 3260685) (lf 1135030260326170720))) (node (node (node (lf 1384581) (lf 9298140896832749518900) (lf 1384581) (lf 1384581)) (node (lf 33538930286613) (lf 87970996813846) (lf 33538930286613) (lf 33538930286613)) (lf 1135030266232520908) (lf 3506533)) (node (node (lf 1220629) (lf 8412697184591615311930) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 103365099356196) (lf 8523341883) (lf 8523341883)) (lf 909387) (lf 918833285130780677)) (node (node (lf 990895282450497676) (lf 138546921832534) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15638077641) (lf 120959433146436) (lf 15638077641) (lf 15638077641)) (lf 8389566565) (lf 112159112347724)) (node (node (lf 15637881001) (lf 8117288046444081840142) (lf 15637881001) (lf 15637881001)) (lf 1080978823225868432) (lf 3195173) (lf 8456552453))) (node (node (node (lf 11476787339) (lf 102263037575222) (lf 11476787339) (lf 11476787339)) (node (lf 11437260579116744491030) (lf 999917874599100438) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123710025212065) (lf 3359091)) (node (node (lf 3825410071) (lf 102263037935674) (lf 3825410071) (lf 3825410071)) (node (lf 4094042145) (lf 101166881374256) (lf 4094042145) (lf 4094042145)) (lf 7584194637) (lf 98964502642693)) (node (node (lf 270361) (lf 1135030259856408672) (lf 270361) (lf 270361)) (node (lf 44535388872717) (lf 14899937368) (lf 44535388872717) (lf 44535388872717)) (lf 68726792364093) (lf 9060532302)) (node (node (lf 12685025421) (lf 8117450176030667472910) (lf 12685025421) (lf 12685025421)) (lf 12544200349672228290580) (lf 3277113) (lf 837765193437495342))))) (node (node (node (node (node (lf 286731) (lf 8855274920576303972398) (lf 286731) (lf 286731)) (node (lf 1062946280492531852) (lf 999913476015652878) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 1540279456911474710) (lf 3473723)) (node (node (lf 1207006482449645572) (lf 1080976068271767606) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12416622761) (lf 8117288053041151606810) (lf 12416622761) (lf 12416622761)) (lf 123709890961569) (lf 3252619)) (node (node (lf 5972959257) (lf 1135019264605536332) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 114361021104176) (lf 4765294659) (lf 4765294659)) (lf 16980517101) (lf 102263641554998)) (node (node (lf 2617548835) (lf 1135039055949430896) (lf 2617548835) (lf 2617548835)) (lf 100344237589254090412032012) (lf 14020088509751603462204) (lf 138547391594574))) (node (node (node (lf 1089541) (lf 918833285130797108) (lf 1089541) (lf 1089541)) (node (lf 105015105904783) (lf 87970862596116) (lf 105015105904783) (lf 105015105904783)) (lf 122610379350171) (lf 3211601)) (node (node (lf 1187857) (lf 123152148201526) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 8117414157129253093408) (lf 8389107771) (lf 8389107771)) (lf 128108474179749) (lf 3506559)) (node (node (lf 14698111123) (lf 1026932872072429644) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 999906882032795708) (lf 1630279) (lf 1630279)) (lf 7449927727) (lf 8926511158)) (node (node (lf 56628540203047) (lf 8117414146134136815628) (lf 56628540203047) (lf 56628540203047)) (lf 8707854109071898083468) (lf 3547567) (lf 1026940570868416602))) (node (node (node (lf 1368199) (lf 8043699249423435006004) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 120956211920916) (lf 16174686383) (lf 16174686383)) (lf 8389369933) (lf 3440987)) (node (node (lf 14026940557) (lf 8855355991966666555450) (lf 14026940557) (lf 14026940557)) (node (lf 8523341883) (lf 118757993938976) (lf 8523341883) (lf 8523341883)) (lf 15638241481) (lf 1026916381478387758)) (node (node (lf 12684894357) (lf 1135039055815114830) (lf 12684894357) (lf 12684894357)) (node (lf 5973352521) (lf 999917877283455038) (lf 5973352521) (lf 5973352521)) (lf 1085498367919587536) (lf 1135009369605242938)) (node (node (lf 7046832169) (lf 7010438366023221690382) (lf 7046832169) (lf 7046832169)) (lf 101553901350691461298454544) (lf 3178773) (lf 125353386098788))) (node (node (node (lf 1384601) (lf 9298185932829023305780) (lf 1384601) (lf 1384601)) (node (lf 93091568025196665124454420) (lf 7969849206241004863510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1843297) (lf 3309929)) (node (node (lf 810731505810817156) (lf 8412724206189379584058) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819316910) (lf 101166210285606) (lf 12819316910) (lf 12819316910)) (lf 109412288176133264657432618) (lf 98961818288133)) (node (node (lf 2214780943) (lf 1026940570264436826) (lf 2214780943) (lf 2214780943)) (node (lf 6107537483) (lf 999917877820325958) (lf 6107537483) (lf 6107537483)) (lf 958517) (lf 1135019265209892940)) (node (node (lf 1433771) (lf 8117360104038119899150) (lf 1433771) (lf 1433771)) (lf 745555) (lf 3440943) (lf 131950456062064)))) (node (node (node (node (lf 1335429) (lf 9298077843139431333934) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 999920073085517838) (lf 1433647) (lf 1433647)) (lf 5973401673) (lf 3375425)) (node (node (lf 1187981) (lf 125351037091894) (lf 1187981) (lf 1187981)) (node (lf 33539064422427) (lf 96767358402586) (lf 33539064422427) (lf 33539064422427)) (lf 8302034753247350751392) (lf 3375485)) (node (node (lf 12416393367) (lf 1080976068271849548) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 127555160834096) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 9060335670)) (node (node (lf 1351717) (lf 7010402336126691033100) (lf 1351717) (lf 1351717)) (lf 114912724082885) (lf 139104060407996) (lf 119855827861590))) (node (node (node (lf 565253) (lf 7527109350565335220276) (lf 565253) (lf 565253)) (node (lf 8781442908838841073806) (lf 7010510426915794632724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 120960977551514) (lf 3375445)) (node (node (lf 5435957263) (lf 125351171489846) (lf 5435957263) (lf 5435957263)) (node (lf 12685107381) (lf 999903581618815008) (lf 12685107381) (lf 12685107381)) (lf 57731273252903) (lf 119855827861509)) (node (node (lf 981886983751221386) (lf 9298239989218691383372) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217785703672605851654) (lf 114361826410556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194287) (lf 102263641718842)) (node (node (lf 783718705347707014) (lf 104463000387596) (lf 783718705347707014) (lf 783718705347707014)) (lf 12322920481182758551566) (lf 3227913) (lf 1080983766396960858))) (node (node (node (lf 1106053) (lf 981883680853704756) (lf 1106053) (lf 1106053)) (node (lf 16174686353) (lf 8117261029244364079126) (lf 16174686353) (lf 16174686353)) (lf 139103053766861) (lf 3318163)) (node (node (lf 1204243) (lf 1008908577555464250) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 14899478560) (lf 516143) (lf 516143)) (lf 1080992018976014504) (lf 1135002772535476270)) (node (node (lf 12684796045) (lf 119855223881814) (lf 12684796045) (lf 12684796045)) (node (lf 14027399367) (lf 14899724350) (lf 14027399367) (lf 14027399367)) (lf 1085498367650955440) (lf 112155421147141)) (node (node (lf 12416524455) (lf 82472901722126) (lf 12416524455) (lf 12416524455)) (lf 132506252353741) (lf 3326229) (lf 1135032459483644004))) (node (node (node (lf 1138699) (lf 1080962875072053300) (lf 1138699) (lf 1138699)) (node (lf 103366442524820) (lf 8117450180428713984022) (lf 103366442524820) (lf 103366442524820)) (lf 53332287299617) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 1008908579568877626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819316910) (lf 8117423167627042734118) (lf 12819316910) (lf 12819316910)) (lf 1958091) (lf 1026919680013271092)) (node (node (lf 4228079639) (lf 1135026961321525338) (lf 4228079639) (lf 4228079639)) (node (lf 13758980235) (lf 999917878491414608) (lf 13758980235) (lf 13758980235)) (lf 15638143161) (lf 112159246762060)) (node (node (lf 12550791339) (lf 103363622961166) (lf 12550791339) (lf 12550791339)) (lf 5570600981) (lf 3391797) (lf 6862999539014284247086)))) (node (node (node (node (lf 1597575) (lf 9298140893534214635566) (lf 1597575) (lf 1597575)) (node (lf 105015240155307) (lf 5903633724897170210836) (lf 105015240155307) (lf 105015240155307)) (lf 15101272217) (lf 3547567)) (node (node (lf 5301739535) (lf 131948912230454) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124557991190806554) (lf 114359544709146) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1013430876934635680) (lf 3473789)) (node (node (lf 14563877013) (lf 8412697194487219961932) (lf 14563877013) (lf 14563877013)) (node (lf 125907571876035) (lf 8117450199120411656248) (lf 125907571876035) (lf 125907571876035)) (lf 1941709) (lf 8926314550)) (node (node (lf 10773348927598900822020) (lf 82472767504396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 114912724033677) (lf 210015244730430) (lf 138546787303429))) (node (node (node (lf 1613957) (lf 8264979113515059462196) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 103364025614356) (lf 1450033) (lf 1450033)) (lf 53332555817037) (lf 3539285)) (node (node (lf 3288604689) (lf 131948912361526) (lf 3288604689) (lf 3288604689)) (node (lf 1548469) (lf 107762877497376) (lf 1548469) (lf 1548469)) (lf 1908841) (lf 810743599364210734)) (node (node (lf 14832378011) (lf 1080983764853276750) (lf 14832378011) (lf 14832378011)) (node (lf 13423403142) (lf 14899707964) (lf 13423403142) (lf 13423403142)) (lf 13577312605488510992432) (lf 981886982408585274)) (node (node (lf 2751782949) (lf 118756651761676) (lf 2751782949) (lf 2751782949)) (lf 62127843434573) (lf 3178765) (lf 119855223881735))) (node (node (node (lf 1646727) (lf 1135006070466068532) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 7969714098252183502870) (lf 3959873587) (lf 3959873587)) (lf 15101305037) (lf 3514795)) (node (node (lf 10134659219) (lf 1135009369000951866) (lf 10134659219) (lf 10134659219)) (node (lf 4228341815) (lf 96768029491236) (lf 4228341815) (lf 4228341815)) (lf 893003) (lf 98964972421172)) (node (node (lf 990879889287708812) (lf 1135032458745249878) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14564270277) (lf 114362363281476) (lf 14564270277) (lf 14564270277)) (lf 811059) (lf 1008918475777507404)) (node (node (lf 15637749925) (lf 84671925010446) (lf 15637749925) (lf 15637749925)) (lf 132506252353681) (lf 3490079) (lf 138546787434501))) (node (node (node (lf 2885804043) (lf 1026922976333217846) (lf 2885804043) (lf 2885804043)) (node (lf 11437260579666835947558) (lf 8117504223624242528278) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1585320401054597152) (lf 3457393)) (node (node (lf 10134634630) (lf 1026922978078392378) (lf 10134634630) (lf 10134634630)) (node (lf 4228259873) (lf 120957419880486) (lf 4228259873) (lf 4228259873)) (lf 1941613) (lf 1080962875541815348)) (node (node (lf 1288063580436119566) (lf 123153758863456) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 44535388921925) (lf 14899871824) (lf 44535388921925) (lf 44535388921925)) (lf 1007707) (lf 125351037091845)) (node (node (lf 12685025445) (lf 8117423154432903200782) (lf 12685025445) (lf 12685025445)) (lf 5973254165) (lf 3408183) (lf 1135002771930923054)))) (node (node (node (node (lf 1335443) (lf 9298167915131978907694) (lf 1335443) (lf 1335443)) (node (lf 131403519221927) (lf 82473304375316) (lf 131403519221927) (lf 131403519221927)) (lf 12765696388745191374874) (lf 3457357)) (node (node (lf 783705509597364358) (lf 1080983764853276726) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103366643761306) (lf 8117360113933724549152) (lf 103366643761306) (lf 103366643761306)) (lf 57731139018789) (lf 3383707)) (node (node (lf 1269787) (lf 981896877409255500) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 14899675192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584211023) (lf 138547391594550)) (node (node (lf 12148088997) (lf 90169349013516) (lf 12148088997) (lf 12148088997)) (lf 8117504253868195217548) (lf 3195139) (lf 9060728918))) (node (node (node (lf 319495) (lf 9297996781644673400884) (lf 319495) (lf 319495)) (node (lf 7583703057) (lf 107762072190996) (lf 7583703057) (lf 7583703057)) (lf 68725718605901) (lf 3277145)) (node (node (lf 11879456911) (lf 918836583800078394) (lf 11879456911) (lf 11879456911)) (node (lf 1564735) (lf 8117504229121800667168) (lf 1564735) (lf 1564735)) (lf 62129454227529) (lf 918829990555516974)) (node (node (lf 12684845197) (lf 1135030259721961550) (lf 12684845197) (lf 12684845197)) (node (lf 5436416071) (lf 108864402407486) (lf 5436416071) (lf 5436416071)) (lf 132507192074417) (lf 102263641915450)) (node (node (lf 3288670245) (lf 7010429358823966933006) (lf 3288670245) (lf 3288670245)) (lf 62128917192781) (lf 3293453) (lf 1135030260460388448))) (node (node (node (lf 1646725) (lf 981883683269722164) (lf 1646725) (lf 1646725)) (node (lf 31339638464533) (lf 8117360108436166410262) (lf 31339638464533) (lf 31339638464533)) (lf 15034212570) (lf 3408231)) (node (node (lf 3556974613) (lf 981886980193992762) (lf 3556974613) (lf 3556974613)) (node (lf 69823216672815) (lf 104464611000356) (lf 69823216672815) (lf 69823216672815)) (lf 909355) (lf 918833288956182580)) (node (node (lf 990895282853150860) (lf 8855446081551400173658) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15638143177) (lf 14899773508) (lf 15638143177) (lf 15638143177)) (lf 1024117) (lf 112159246565452)) (node (node (lf 1400875) (lf 999887087736193038) (lf 1400875) (lf 1400875)) (lf 1080987069898653840) (lf 3227941) (lf 8926511206))) (node (node (node (lf 13624270987) (lf 112155421147190) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 8560280124589605617686) (lf 1515577) (lf 1515577)) (lf 123710025179345) (lf 3391859)) (node (node (lf 5972893719) (lf 9298239979323086733370) (lf 5972893719) (lf 5972893719)) (node (lf 3825606689) (lf 103365904662576) (lf 3825606689) (lf 3825606689)) (lf 8389501029) (lf 98964973010996)) (node (node (lf 794657) (lf 1135032458745266276) (lf 794657) (lf 794657)) (node (lf 59929625501773) (lf 14899970140) (lf 59929625501773) (lf 59929625501773)) (lf 14020088513050675347548) (lf 131948912164869)) (node (node (lf 15906250893) (lf 107761669537806) (lf 15906250893) (lf 15906250893)) (lf 12544308438262308438036) (lf 3309881) (lf 8043618181331607306286))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297996778346138517550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877965000844) (lf 114358739402766) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1540278906820018198) (lf 3506491)) (node (node (lf 1207006482650996740) (lf 1135019264605519926) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12416622745) (lf 999887088541499418) (lf 12416622745) (lf 12416622745)) (lf 123709890896033) (lf 3449251)) (node (node (lf 5973155865) (lf 112158642389068) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 118759067680816) (lf 13356277955) (lf 13356277955)) (lf 16175177933) (lf 112155286749189)) (node (node (lf 11208532131) (lf 855762001170251790) (lf 11208532131) (lf 11208532131)) (lf 100344827939109294114947084) (lf 16980476124) (lf 138547525812302))) (node (node (node (lf 106501) (lf 1008905279020384308) (lf 106501) (lf 106501)) (node (lf 105015105872015) (lf 6789140490831622602772) (lf 105015105872015) (lf 105015105872015)) (lf 122060556427466) (lf 3244369)) (node (node (lf 1140973581) (lf 1080987063388209206) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860085) (lf 103364830920736) (lf 68723570860085) (lf 68723570860085)) (lf 129757943210180) (lf 3539327)) (node (node (lf 12550627467) (lf 9298185946023162839116) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 107764756545596) (lf 47834058006599) (lf 47834058006599)) (lf 8523735119) (lf 918836583665713157)) (node (node (lf 88858040197222780681601030) (lf 999902480764993548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535523106831) (lf 3383707) (lf 119853613268997))) (node (node (node (lf 1630343) (lf 8265060178308352278580) (lf 1630343) (lf 1630343)) (node (lf 132503030849705) (lf 14899380244) (lf 132503030849705) (lf 132503030849705)) (lf 123709890977997) (lf 3473755)) (node (node (lf 11879587985) (lf 9298077849736501100602) (lf 11879587985) (lf 11879587985)) (node (lf 4228309039) (lf 999920074293477408) (lf 4228309039) (lf 4228309039)) (lf 15638241449) (lf 95664357097477)) (node (node (lf 14832378005) (lf 138546921832526) (lf 14832378005) (lf 14832378005)) (node (lf 7047094345) (lf 118760007204926) (lf 7047094345) (lf 7047094345)) (lf 1085498367919587504) (lf 1135009369739460666)) (node (node (lf 7046897705) (lf 7231799294908138962958) (lf 7046897705) (lf 7046897705)) (lf 101553901350691461164236816) (lf 3195157) (lf 1080989262411497477))) (node (node (node (lf 1646745) (lf 1135006070466199604) (lf 1646745) (lf 1646745)) (node (lf 101716973625493) (lf 999903580947726358) (lf 101716973625493) (lf 101716973625493)) (lf 53332555800657) (lf 3391851)) (node (node (lf 1237015) (lf 1008908577958264890) (lf 1237015) (lf 1237015)) (node (lf 1564858) (lf 103365233573926) (lf 1564858) (lf 1564858)) (lf 1958125) (lf 981883680853491717)) (node (node (lf 4228128791) (lf 1135026961187127386) (lf 4228128791) (lf 4228128791)) (node (lf 6107553867) (lf 999920076843614278) (lf 6107553867) (lf 6107553867)) (lf 1908953) (lf 1135019265344110668)) (node (node (lf 1400995) (lf 96766553096206) (lf 1400995) (lf 1400995)) (lf 6107619411) (lf 3457327) (lf 138546921832453)))) (node (node (node (node (lf 1138823) (lf 918829989951537198) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 120955809267726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5973401625) (lf 3408193)) (node (node (lf 13758505101) (lf 131948912164918) (lf 13758505101) (lf 13758505101)) (node (lf 94905178124558541550665770) (lf 103364428267546) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1013431976714764448) (lf 3391869)) (node (node (lf 14563877015) (lf 1135019264605601868) (lf 14563877015) (lf 14563877015)) (node (lf 55530505150531) (lf 8560136028093227171896) (lf 55530505150531) (lf 55530505150531)) (lf 1941733) (lf 123154362794038)) (node (node (lf 10773132748219717271556) (lf 78074720927756) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 121510062301387) (lf 139104060407996) (lf 123154362794070))) (node (node (node (lf 1155205) (lf 837768491972378676) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651726) (lf 96766955749396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 122060489179290) (lf 3424597)) (node (node (lf 2214731789) (lf 1080989262411497526) (lf 2214731789) (lf 2214731789)) (node (lf 1548475) (lf 104464342564896) (lf 1548475) (lf 1548475)) (lf 13208364209916567371846) (lf 9060532229)) (node (node (lf 10805797013) (lf 1080976069211586636) (lf 10805797013) (lf 10805797013)) (node (lf 109964519030918) (lf 118759872987196) (lf 109964519030918) (lf 109964519030918)) (lf 1974385) (lf 102260353220613)) (node (node (lf 92370185240710) (lf 107761535320076) (lf 92370185240710) (lf 92370185240710)) (lf 12322920480632667160590) (lf 3260681) (lf 1135026961791287386))) (node (node (node (lf 1187975) (lf 1008905279020580916) (lf 1187975) (lf 1187975)) (node (lf 1080961229026295952) (lf 999883789738131478) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832853197) (lf 3375457)) (node (node (lf 1543675923) (lf 102261427126330) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 127554087092256) (lf 8523341871) (lf 8523341871)) (lf 909421) (lf 1135002772669693998)) (node (node (lf 14832279693) (lf 1080987063388209238) (lf 14832279693) (lf 14832279693)) (node (lf 14564270279) (lf 127556100358206) (lf 14564270279) (lf 14564270279)) (lf 1085497268139327664) (lf 112159246368844)) (node (node (lf 15637749927) (lf 5903651735997144842254) (lf 15637749927) (lf 15637749927)) (lf 123709085556881) (lf 3162391) (lf 125353252077668))) (node (node (node (lf 1006739467) (lf 1135006070600597556) (lf 1006739467) (lf 1006739467)) (node (lf 103366241058964) (lf 8117459187627968741398) (lf 103366241058964) (lf 103366241058964)) (lf 1585320401323098192) (lf 3375473)) (node (node (lf 83573018345606) (lf 1026922976467779642) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228358177) (lf 104464745218086) (lf 4228358177) (lf 4228358177)) (lf 1958059) (lf 98962892029957)) (node (node (lf 4228079631) (lf 9298185957018279116896) (lf 4228079631) (lf 4228079631)) (node (lf 14698504387) (lf 118761215164496) (lf 14698504387) (lf 14698504387)) (lf 15571026104) (lf 9060401230)) (node (node (lf 12550758563) (lf 7231979438893234110478) (lf 12550758563) (lf 12550758563)) (lf 6241853509) (lf 3424565) (lf 8264952088618760306734)))) (node (node (node (node (lf 1204363) (lf 981880384734838830) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 7010438369321756573716) (lf 97318524510351) (lf 97318524510351)) (lf 123159866572952) (lf 3342663)) (node (node (lf 5301723147) (lf 138546787303478) (lf 5301723147) (lf 5301723147)) (node (lf 105016045559963) (lf 120956614574106) (lf 105016045559963) (lf 105016045559963)) (lf 827491) (lf 3506557)) (node (node (lf 12416458905) (lf 981896875798642764) (lf 12416458905) (lf 12416458905)) (node (lf 125907840311491) (lf 8560172056890246201400) (lf 125907840311491) (lf 125907840311491)) (lf 1957999) (lf 131950321729590)) (node (node (lf 10773348927599102173188) (lf 8117288045344570212364) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 130306960662733) (lf 1720444884832075838) (lf 138547391594582))) (node (node (node (lf 1105927) (lf 8412553066105004310580) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 8117423157731438084116) (lf 3288719401) (lf 3288719401)) (lf 68725987057755) (lf 3424599)) (node (node (lf 5436088337) (lf 1135039055815114806) (lf 5436088337) (lf 5436088337)) (node (lf 16980091061) (lf 8117459193125526880288) (lf 16980091061) (lf 16980091061)) (lf 62129454243941) (lf 95666437537838)) (node (node (lf 10403094669) (lf 1135026961187029070) (lf 10403094669) (lf 10403094669)) (node (lf 13356253318) (lf 127555966140476) (lf 13356253318) (lf 13356253318)) (lf 13577312605488510795824) (lf 1008908580172857402)) (node (node (lf 3288670247) (lf 120955675049996) (lf 3288670247) (lf 3288670247)) (lf 62128917192783) (lf 3195149) (lf 119855828156506))) (node (node (node (lf 1187973) (lf 98964502921268) (lf 1187973) (lf 1187973)) (node (lf 1482805) (lf 8117288050842128351254) (lf 1482805) (lf 1482805)) (lf 16980386013) (lf 3424613)) (node (node (lf 10403094675) (lf 102263037804602) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 7231952429390097743908) (lf 69823216705591) (lf 69823216705591)) (lf 892971) (lf 837768490630152197)) (node (node (lf 990895282853200020) (lf 1135039055815114838) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15638012101) (lf 118760409858116) (lf 15638012101) (lf 15638012101)) (lf 679987) (lf 1026932871938015237)) (node (node (lf 12416589993) (lf 6125039686479826386958) (lf 12416589993) (lf 12416589993)) (lf 1080987069898653896) (lf 3522847) (lf 138547391594598))) (node (node (node (lf 9597722763) (lf 1080966172666970166) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579666835947542) (lf 999913476552523798) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 123710025212121) (lf 3482023)) (node (node (lf 1677910037) (lf 1080966172667330618) (lf 1677910037) (lf 1677910037)) (node (lf 4094107697) (lf 14899527718) (lf 4094107697) (lf 4094107697)) (lf 7584194661) (lf 1135006071070359604)) (node (node (lf 1288063580033433614) (lf 9298240000213807661152) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 51132727140421) (lf 999920078051573848) (lf 51132727140421) (lf 51132727140421)) (lf 1007675) (lf 125353386082382)) (node (node (lf 11879620749) (lf 999903580410855438) (lf 11879620749) (lf 11879620749)) (lf 6241689621) (lf 3424567) (lf 95665967775790)))) (node (node (node (node (lf 1597587) (lf 1008901982499110958) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 7010483405318030360596) (lf 105015240155279) (lf 105015240155279)) (lf 12765696388745191309338) (lf 3490125)) (node (node (lf 79174434898054) (lf 1135026961187029046) (lf 79174434898054) (lf 79174434898054)) (node (lf 104466155389082) (lf 96767761055776) (lf 104466155389082) (lf 104466155389082)) (lf 107598678076773038304280644) (lf 3408255)) (node (node (lf 3959644179) (lf 8855446073854818779212) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 999903583497863228) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584210991) (lf 138546787041287)) (node (node (lf 15369412773) (lf 8117360102938608271372) (lf 15369412773) (lf 15369412773)) (lf 8707800064226900869260) (lf 3227907) (lf 1008926172358901850))) (node (node (node (lf 581639) (lf 837768495193604148) (lf 581639) (lf 581639)) (node (lf 11216124826914795094032) (lf 118757188632596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6510321741) (lf 3342681)) (node (node (lf 14026940559) (lf 918836584336949306) (lf 14026940559) (lf 14026940559)) (node (lf 4228341815) (lf 999913477223612448) (lf 4228341815) (lf 4228341815)) (lf 13282160193960214593576) (lf 95666571952174)) (node (node (lf 14832328845) (lf 123153758814286) (lf 14832328845) (lf 14832328845)) (node (lf 5973286983) (lf 8117504245614475083838) (lf 5973286983) (lf 5973286983)) (lf 132507191877809) (lf 1080966172666970117)) (node (node (lf 3825541157) (lf 81373390077966) (lf 3825541157) (lf 3825541157)) (lf 62127843418129) (lf 3326221) (lf 123154363039840))) (node (node (node (lf 1253521) (lf 8855446060660679245876) (lf 1253521) (lf 1253521)) (node (lf 33538661720085) (lf 96767089967126) (lf 33538661720085) (lf 33538661720085)) (lf 15034212570) (lf 3424615)) (node (node (lf 10182836929063844724740) (lf 8855419042361449857082) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341879) (lf 8117360117232259432486) (lf 8523341879) (lf 8523341879)) (lf 811083) (lf 918833289090400308)) (node (node (lf 2214813719) (lf 9298167939321234718810) (lf 2214813719) (lf 2214813719)) (node (lf 1663051) (lf 127556503011396) (lf 1663051) (lf 1663051)) (lf 8389566517) (lf 1080976068271767557)) (node (node (lf 3959808043) (lf 87970459942926) (lf 3959808043) (lf 3959808043)) (lf 1080987069898621072) (lf 3260709) (lf 9060728934))) (node (node (node (lf 1155085) (lf 112155958018102) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 120956346138646) (lf 3825655861) (lf 3825655861)) (lf 123710025179297) (lf 3424627)) (node (node (lf 2214797333) (lf 1080966173606936634) (lf 2214797333) (lf 2214797333)) (node (lf 1441185969646010416) (lf 104465416306736) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 7315693645) (lf 98964502642695)) (node (node (lf 15100813465) (lf 1135032458879664228) (lf 15100813465) (lf 15100813465)) (node (lf 51132727140365) (lf 127558113624156) (lf 51132727140365) (lf 51132727140365)) (lf 14020088513050675347516) (lf 131950321729614)) (node (node (lf 12684927117) (lf 999907978457432078) (lf 12684927117) (lf 12684927117)) (lf 12544308438262711091220) (lf 3359035) (lf 8264979110216524578862))))) (node (node (node (node (node (lf 1138821) (lf 837765196658720814) (lf 1138821) (lf 1138821)) (node (lf 1062952877562298508) (lf 999917874062229518) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 1777753) (lf 3522875)) (node (node (lf 1155211) (lf 112158642372662) (lf 1155211) (lf 1155211)) (node (lf 101716906541208) (lf 87971265249306) (lf 101716906541208) (lf 101716906541208)) (lf 123709622460577) (lf 3187075)) (node (node (lf 10268893333) (lf 981896874993303628) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 120958090969136) (lf 13624713411) (lf 13624713411)) (lf 1974509) (lf 112159112134710)) (node (node (lf 11476967587) (lf 972881979761164350) (lf 11476967587) (lf 11476967587)) (lf 100344827939107644646129676) (lf 16980476092) (lf 9060728910))) (node (node (node (lf 172037) (lf 1026919677798301748) (lf 172037) (lf 172037)) (node (lf 7010555477762724118670) (lf 6936714443421567451156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 122060556427418) (lf 3260753)) (node (node (lf 2214731791) (lf 1135030259721961526) (lf 2214731791) (lf 2214731791)) (node (lf 8389107765) (lf 7231979448788838760480) (lf 8389107765) (lf 8389107765)) (lf 129757943210148) (lf 9060139013)) (node (node (lf 14698111115) (lf 1135019264605732940) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990211) (lf 108864268189756) (lf 47834057990211) (lf 47834057990211)) (lf 8523735087) (lf 918836587491065914)) (node (node (lf 88859811084653856798556166) (lf 103363488743436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 43435743043599) (lf 3178761) (lf 119855827959898))) (node (node (node (lf 335889) (lf 9298077846437966217268) (lf 335889) (lf 335889)) (node (lf 132503030849681) (lf 5903651740395191353366) (lf 132503030849681) (lf 132503030849681)) (lf 139103322218715) (lf 3490139)) (node (node (lf 14027071633) (lf 918836587021303866) (lf 14027071633) (lf 14027071633)) (node (lf 516151) (lf 8560280130087163756576) (lf 516151) (lf 516151)) (lf 16175145161) (lf 95666437931054)) (node (node (lf 14832377997) (lf 1080983764853276758) (lf 14832377997) (lf 14832377997)) (node (lf 7047159881) (lf 8560280146579838173246) (lf 7047159881) (lf 7047159881)) (lf 8892402629997261095088) (lf 102263037575173)) (node (node (lf 11342766245) (lf 8117243010447808053262) (lf 11342766245) (lf 11342766245)) (lf 123709085556937) (lf 3227925) (lf 1080989263820882020))) (node (node (node (lf 1646761) (lf 98964503052340) (lf 1646761) (lf 1646761)) (node (lf 846777897163456660) (lf 104463671476246) (lf 846777897163456660) (lf 846777897163456660)) (lf 53332555800609) (lf 3441003)) (node (node (lf 5838675991) (lf 8855446063959214129210) (lf 5838675991) (lf 5838675991)) (node (lf 12819316910) (lf 7231979452087373643814) (lf 12819316910) (lf 12819316910)) (lf 1941707) (lf 981883683739484212)) (node (node (lf 4228128783) (lf 9298239996915272777818) (lf 4228128783) (lf 4228128783)) (node (lf 13758980291) (lf 120959567364166) (lf 13758980291) (lf 13758980291)) (lf 1908921) (lf 112158642372613)) (node (node (lf 1532075) (lf 101164599672846) (lf 1532075) (lf 1532075)) (lf 6241804357) (lf 3244337) (lf 138547391611004)))) (node (node (node (node (lf 1204359) (lf 1135002771931119662) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 14899331086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12691792317210438467608) (lf 3473729)) (node (node (lf 1679501) (lf 138546787237942) (lf 1679501) (lf 1679501)) (node (lf 94905178124558541550665754) (lf 999903581216161818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1013431976714698912) (lf 3416479)) (node (node (lf 10805780629) (lf 112158642454604) (lf 10805780629) (lf 10805780629)) (node (lf 5167980613) (lf 103366441533496) (lf 5167980613) (lf 5167980613)) (lf 16980484301) (lf 125353251864630)) (node (node (lf 10773348921001831055364) (lf 5903624713299868942348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 121509793849541) (lf 210015244730478) (lf 125353386082390))) (node (node (node (lf 1220741) (lf 837768492509249588) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715618958) (lf 7231952420594004721684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1810525) (lf 3473749)) (node (node (lf 3288473613) (lf 1135032458745249846) (lf 3288473613) (lf 3288473613)) (node (lf 16980091067) (lf 7674728328156437577760) (lf 16980091067) (lf 16980091067)) (lf 13208364209916567371814) (lf 131950455947269)) (node (node (lf 10805797005) (lf 1135019264740130892) (lf 10805797005) (lf 10805797005)) (node (lf 109964519030918) (lf 999920076172525628) (lf 109964519030918) (lf 109964519030918)) (lf 62129454063665) (lf 102263641784378)) (node (node (lf 95668787273862) (lf 108861046964236) (lf 95668787273862) (lf 95668787273862)) (lf 1712209) (lf 3293449) (lf 1135026961925505114))) (node (node (node (lf 1253511) (lf 1135006070466002996) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 84672461881366) (lf 3691421747) (lf 3691421747)) (lf 16980353243) (lf 3408225)) (node (node (lf 1812111379) (lf 1135009369000886330) (lf 1812111379) (lf 1812111379)) (node (lf 1040447) (lf 7010510435711887654948) (lf 1040447) (lf 1040447)) (lf 893027) (lf 95666438127662)) (node (node (lf 14832607373) (lf 1135030259721961558) (lf 14832607373) (lf 14832607373)) (node (lf 15638012103) (lf 7674737355146901635140) (lf 15638012103) (lf 15638012103)) (lf 958547) (lf 981896874993221637)) (node (node (lf 11879653541) (lf 7010456380421731205134) (lf 11879653541) (lf 11879653541)) (lf 132505178579089) (lf 3211543) (lf 125353386295396))) (node (node (node (lf 1812045835) (lf 918836583665713206) (lf 1812045835) (lf 1812045835)) (node (lf 31339772698647) (lf 999907978994302998) (lf 31339772698647) (lf 31339772698647)) (lf 1585320401323098144) (lf 3408241)) (node (node (lf 83573018345606) (lf 8855464078357723643962) (lf 83573018345606) (lf 83573018345606)) (node (lf 4228325425) (lf 107763280150566) (lf 4228325425) (lf 4228325425)) (lf 1663147) (lf 98965107032116)) (node (node (lf 4228046863) (lf 1026943868799320160) (lf 4228046863) (lf 4228046863)) (node (lf 14698504331) (lf 999920077514702928) (lf 14698504331) (lf 14698504331)) (lf 1024123) (lf 119855827861582)) (node (node (lf 11879669925) (lf 7674701296663068655630) (lf 11879669925) (lf 11879669925)) (lf 7852499033) (lf 3506485) (lf 9297969756748374245422)))) (node (node (node (node (lf 1335435) (lf 8412724199592309817390) (lf 1335435) (lf 1335435)) (node (lf 105015240155303) (lf 7969669061156398088212) (lf 105015240155303) (lf 105015240155303)) (lf 1794139) (lf 3375437)) (node (node (lf 5301985295) (lf 1008926169741606966) (lf 5301985295) (lf 5301985295)) (node (lf 104466222637226) (lf 14899429402) (lf 104466222637226) (lf 104466222637226)) (lf 843875) (lf 3539325)) (node (node (lf 14563942553) (lf 8855419052257054507084) (lf 14563942553) (lf 14563942553)) (node (lf 125907840344261) (lf 8560280143281303289912) (lf 125907840344261) (lf 125907840344261)) (lf 7584211047) (lf 131950455947318)) (node (node (lf 12148056227) (lf 87970325725196) (lf 12148056227) (lf 12148056227)) (lf 121509793800333) (lf 1720444884832075838) (lf 138547525812310))) (node (node (node (lf 122887) (lf 837768493582991412) (lf 122887) (lf 122887)) (node (lf 7583703087) (lf 104463537258516) (lf 7583703087) (lf 7583703087)) (lf 6241869901) (lf 3490135)) (node (node (lf 9731956877) (lf 131949851967542) (lf 9731956877) (lf 9731956877)) (node (lf 16980091061) (lf 999907979665391648) (lf 16980091061) (lf 16980091061)) (lf 62129454243913) (lf 837765197128482862)) (node (node (lf 12684845205) (lf 119855223881806) (lf 12684845205) (lf 12684845205)) (node (lf 1646665) (lf 107764890763326) (lf 1646665) (lf 1646665)) (lf 13577312605488242360368) (lf 1026922978682372154)) (node (node (lf 3825541159) (lf 14899314700) (lf 3825541159) (lf 3825541159)) (lf 53331750412305) (lf 3244301) (lf 123152148201477))) (node (node (node (lf 1253509) (lf 8265123228703135580212) (lf 1253509) (lf 1253509)) (node (lf 33538930286629) (lf 999887088273063958) (lf 33538930286629) (lf 33538930286629)) (lf 16980353229) (lf 3457381)) (node (node (lf 10403111059) (lf 8265123232001670463546) (lf 10403111059) (lf 10403111059)) (node (lf 4228341807) (lf 8117414159328276348964) (lf 4228341807) (lf 4228341807)) (lf 909411) (lf 837768495797583924)) (node (node (lf 990895282853200012) (lf 131949851967574) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14564335817) (lf 999920076709396548) (lf 14564335817) (lf 14564335817)) (lf 13651140117477859147826) (lf 112157031759877)) (node (node (lf 15637815465) (lf 7010483402019495477262) (lf 15637815465) (lf 15637815465)) (lf 1008921229187940496) (lf 3178789) (lf 138547525812326))) (node (node (node (lf 10403045515) (lf 1135009369000722486) (lf 10403045515) (lf 10403045515)) (node (lf 11437260579666835849238) (lf 114359276273686) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123710025212113) (lf 3506545)) (node (node (lf 2214797335) (lf 1135009369001082938) (lf 2214797335) (lf 2214797335)) (node (lf 4094107681) (lf 8117396151526836600880) (lf 4094107681) (lf 4094107681)) (lf 8389533805) (lf 1135006071204577332)) (node (node (lf 1318945) (lf 1080987064327864416) (lf 1318945) (lf 1318945)) (node (lf 59928820162629) (lf 120960775323736) (lf 59928820162629) (lf 59928820162629)) (lf 2072701) (lf 6845743109)) (node (node (lf 15906250917) (lf 104463134605326) (lf 15906250917) (lf 15906250917)) (lf 12544308438262711205956) (lf 3473719) (lf 7527109347266800336942)))) (node (node (node (node (lf 1597603) (lf 9298185929530488422446) (lf 1597603) (lf 1597603)) (node (lf 131404458762415) (lf 7969714097152671875092) (lf 131404458762415) (lf 131404458762415)) (lf 104576584816600607743361050) (lf 3457359)) (node (node (lf 95667176464518) (lf 119855223881782) (lf 95667176464518) (lf 95667176464518)) (node (lf 1548349) (lf 8117396142730743578656) (lf 1548349) (lf 1548349)) (lf 107598678076773038304280612) (lf 3441023)) (node (node (lf 6107389979) (lf 9298167931624653324364) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 104466221613116) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523735143) (lf 138547525812278)) (node (node (lf 8412526037914533249156) (lf 96766418878476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8707854109071898132620) (lf 3416479) (lf 1026940568519524357))) (node (node (node (lf 1171591) (lf 918833285265195060) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 999920073488171028) (lf 11879702697) (lf 11879702697)) (lf 8389402717) (lf 3359067)) (node (node (lf 10805715085) (lf 8265060181606887161914) (lf 10805715085) (lf 10805715085)) (node (lf 4228341807) (lf 114359947362336) (lf 4228341807) (lf 4228341807)) (lf 16175145189) (lf 981880385204600878)) (node (node (lf 14832607387) (lf 1135032458745249870) (lf 14832607387) (lf 14832607387)) (node (lf 7047028807) (lf 114361960628286) (lf 7047028807) (lf 7047028807)) (lf 132507057660081) (lf 1080966174076698682)) (node (node (lf 7046766629) (lf 5682272792713718054926) (lf 7046766629) (lf 7046766629)) (lf 101553310987325458780586000) (lf 3162383) (lf 125351171489797))) (node (node (node (lf 1384593) (lf 9298167918430513791028) (lf 1384593) (lf 1384593)) (node (lf 93091568025198314593337380) (lf 103364159832086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1835231) (lf 3457383)) (node (node (lf 12147925139) (lf 9298140900131284402234) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 96768163708966) (lf 8523341871) (lf 8523341871)) (lf 811051) (lf 98964972617780)) (node (node (lf 2214813711) (lf 1008926171754922074) (lf 2214813711) (lf 2214813711)) (node (lf 5302231115) (lf 114362497499206) (lf 5302231115) (lf 5302231115)) (lf 958565) (lf 1080976069681348684)) (node (node (lf 3959775267) (lf 90169483231246) (lf 3959775267) (lf 3959775267)) (lf 8855446076609772716176) (lf 3309861) (lf 1135039056419192944))) (node (node (node (lf 1206973497100812292) (lf 981896874993221686) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825639449) (lf 14899396630) (lf 3825639449) (lf 3825639449)) (lf 123710025113761) (lf 3506547)) (node (node (lf 3825410069) (lf 1135009369135480890) (lf 3825410069) (lf 3825410069)) (node (lf 1441185969646010400) (lf 107763951239216) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 8389501005) (lf 102258474139653)) (node (node (lf 15100813457) (lf 1135039055815114854) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 15571075176) (lf 51132458639373) (lf 51132458639373)) (lf 14020088513050675216444) (lf 131950455947342)) (node (node (lf 846773498378748044) (lf 108861181181966) (lf 846773498378748044) (lf 846773498378748044)) (lf 48934106488855) (lf 3391803) (lf 8412553062806469427246))))))
set_option maxRecDepth 524288 in
private def p19517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9c2ae82cd187a09f41568b0e987b1c3c38984fb16a12b860258059001606a402b8255050e1e5439182e30d9e1f6c1628ae08aff15bc2bf4b9183ba2e425e7c57d179e30f230fc6750c3d321616682c30d6d320e1678b5098071a5c2d182fc96a315bc601857c95df2bbc2558b5095c3068c13e8ae084231e0c1084bdb855609b23c1c02d0062090c0f182028bff093c13e827284231e0c10844b189da1522108c6cb190a12c43ea8523096600cc64487c9092a1c6c0d18211095e08cc32d868f0bfe320a108c52303462f6c1084c85859a1f9a641c02d0062080c10481db03ce0a7c3a18bb90e3531ce63980488f73012463980848f071e0c36547ad855a1d0a3cac02d0062079c6424783812e1e0a32fc52b04861512258c7e709621e0a236c43d08d912c62928571006632243e484950f5a14ac3ea86cb059a165c35086750cbe1e5438d81a309611eb63d687b90a4a15c42a183af07961d8c1af87950752188432986a30b2e0b2438d47958faa0ca43ca47ad88c6320c29587ad0a85320e29285710d961c6c16d85970d3a1a3c2ff86cb08c600b401887ad0a8613b41038c87053e1d0c0ee8bd48f5b015402d83d70f061eb41b48c82991312fc2524c87805a00c4642c2ad040d320e3dc805700aa060422e8c8182f62b2a3d6c5250ae200b401983a10b1e10bc34e868f0c8211343d683e306ca106232bc6750cad12b628f84ac8b571a0c2d5804898ff0f0c62bcc570091176602485d9031931f632a86850d2131ee08580688b9b1a1c2e64c79882601a2630c11518c119ee347867b0aad171634485c498ef10e44af4c75809201fc639c5b50b512446221891098e331c42188437123d31c64ae843d123131be1e9806898d30b0c6344c6d84ea1a7c2fac6850be931ae22c815a8cfb1a1433e85568bd71a3c2f546398d0618e22dfc6870b7d180e61f860298d30afc4104c67886e24ba632c6230b6b1a242da4c63822e3186062806898bf0a840ce86f698bb0754264854498b7022c1024835854e0a8c41a47a386521dd23d0c7a30f4201a262cc049031e17662ec85a898af16ac34186248bb71a0c2ed4c558f9a1f3c0344c53970e0bf2628c243189f14ac1164c4d81f204142014c4b9716156c269857a989307940104ba9818e060403283dc8c7f11c45d4863e988f03140c046358d0a18d2622c6530c41310e06480689883184c3034c3f8cea197a5eac57505aa2f5261ec69917c530261d78c089877193c2374c39975a1a2a5dcc575057a2f525c4c5750582047c5c4828f09c22ee261bc3e508312e261608b88986b1a3c3274bd9892e2f62619c51f0b1d30c605d809c84f303a413c4c2f865212b260ac651182930b61aa8068985730a414d432f865e0122614c4ef085517ee32585fa984f0f942014c258a32163a334c66909c5308e0748a7e98430ca45b445938ade164a2cfc59f0d19307e1d98534983b141c1e5839e97cf15cc1b184ff17cd16962ac85a50d1615f260dc1eb09e1301e6038634982f144c60b4c1983ce0ab460bc08f04091a6e34d863e982b15cc20e8c1389b2163a608c17b08e116562928594981f1a34347860c8ca315bc34c869d0b4a167c3458641181d16862d08650981f107420d84d30a9e15ea606c0d701e5302e2048402981308cc29a4c078d0a1a7a602c5710af6300e5ef8c018ae2147c2c84bff89fe160e2ad85828c8f16843234bfd89fe10ec5fdc57117ee15ec5fcc68b0b4a1a643084bf786ca14942b8854f0b1e0f6c20c4bf58d1e19025f9c36b06ce00821edc3db0c812fc632e869e97df1a4c30dc6750c3519be346868f0cdd2fb65c2866c97d703a42024be987c610dc20c4be78d3a167c32086990b4a1a2c21d857b0a9e10625f2c51917c715c42c84be18a1a2f225efcbcf0d312f7617a827297b712bc2f1c5e30cbb1a1432e4bd9865212c25ebc08f040d2f56129828c97a70f84200458f8ae2163a5e8c63f179f1a6c34545e58cea17925e6c5e50cea1a82077c0a1013e005402e80ee8b5b034c071432f8cd616b210dc305065d06ae021821b03552f2e01881c7030a067a198c34f06610c26022830906592e065c0833306920d2c1cc4bc983ce13c2198c04306610b8610b82e0978f010c0e58068978b078c289836909e10cc60d6801f06612b36566852f157d2f0e096813104d9176634485d8977f071c5df4bc1822a06025dfc043030a06b25dec3c700d117f62b785fd0c0a16942d0868b0c8e106c20e854f09a6160216bc2d71777025c0b94bb98aaa107a5dbc5090b0d2ed62b882dd0b2d2ece5d885810cf31a2c2d285fd0cf20a3426f85569763133c26a8557051a19f43428600975f017420a4bad8d3617f25d5c57104a60a4c5cb859097531a6c32643db8b3e1a721eac3d500c20f6a5d3c3b108e12e9613e82fe9747144415c858688db10242364ba186d210aa308c5710a4a163a2d1c5a30c2116262278588973f2e143264b9d81d205c25cdc5110b192e660f3829a972715c42c94b8f8ae22e4c2d2868b0aa217fc2cf869d0b2515461478551171d2e5e34e8b958d1e17fa5c9c5710d32164a5c8c25105192e3e14884d50af92e362b8863f0c8216942cf868b0d3a15ec266858e8ccb138c34e868f0cc92e2e2b983e3087210625c4c573023e0a425c3c60b170b1a6c34c4b838b421a8a5c0c3090669) (ReplayFast.packedGroup 6 0x1064609c69d182532961678b92980f301c201464d8c9e19342cf8b850af613342c74c9d8c8e106a61cc09713ed22ce5ef857c913718c434a489384a20a94446c57d18720a3a228c451191d220e0bf8492895b05745334417957e2ae41d289dc878f223444184ad078e105c459889306522da41a6889a916f0fcc522489b869611242444883911a226c1b284ad078e105c459841111260ca41f28b69116e0d2c6198489193a1a72339c55b19090f1e22f83c7116a32a423044458a1216121e3c8b31126117c45b8c330d4230fc28f84170822125c4468461065230bc259856d04f622cc45b8c330d4a168c34e859f0822156c22286730886220c1e3849302ee3292339c57b16ce13cc27f8673110532ae5618ab907fe296218bc50b062e12922d7c6470b5d2eae1888baa984301dc04d4417882e308243ac10b01d9105e25688b31126105c44d888d06660ca443a88b51953111c653c5110b0921d645b82cf10ea2cec5938c9f855a0b9220bc41708c112b62568c9f116d3296167887505fd327e4598c330d4a168c35185a1114a09ec64f889b111a05ec16782ff053e21d445a8b9b089610bc5d3888290eb0a7c1518875194704a45cc4c9f916630cc35285a304f605ec167830105fe08cc14f8c9f116a32862888586993f2f9c1518883183221d261dc67f18751986155829a8cb70754143463786ca0f9432d866117ea311431b8421075a05a42024c9d97ea10bc20c4401880218d43214c9b837216aa64cc1eb052d325e03b80a095cf2b9c58447b989fa1ee25d5c4371756189a64ac69d17ea189a649ca6707fe2d122c0cbd10b01324622984928cff2fd42cf867e987b03ac2e6859c888b10bc2228c3d0af512b64598893116e2234619832907c212b2647c50f0b09323603b8c30991701dc04e44ad8d421a7c61f8635095a100425984070ad9198e21983630cc5308644688b311260ccc6104c8988662fa2643c1e30a1a13c2642c44118ff13fc2bd444b8a1e112c2c24c61817a027a62fc4570a1e162a628c50f1897115c2c24c3787ca10ec5f4c36308312f6e54b815d14fd2f5e4ee816513952ece1f18bb186ca10625d5c3f70c5a190a5c8c0d701d92e0627f844118091ee6188849c8d1f13ec2c0468982c62b2a343c0bb013d16662cc859c8c4f0d8c3134685807a2f6a341c0250f711a062b78bb280f700fc03d467f8ade312a268c4d1176115462b785508ceb0a8c62f4673808a2e02335c2d5175519a62ba8b90895b125c256466783aa3182331c573186d03be02080ee8ca7144c5eb46278ae62fa224ec4950939037601380dc832700a40c9418f8052063a0c8c02903210636014818c81070094041407f804a01fa040c02501010216012808481d700e40754099806e02620d3c03b034d069601d81a4832b00a40ca432b807a0caa257c497095d177633585dc8b7319ac2dc46138cd6189a002c6830009171e34185c68be3184c2f845d58c26175231bc6530c6d18c632986308c3b194c30e45d38ca6174a32ac6750cd1192e33a86728bdb1a142f6462d8d0a18b231ec6850ca91826304863c8c53182431446158c1218522f0c64b0cc5177e32585de8b371a242cd45998d0e16622d8c6870bc1155e34085568b5f19fc2ab44e38cce138a024c5b1009116a62d780488b4f16a4024459d8b4e0122002c59d0009166e2cd80048c0f181c30986a517c50a4616c811f051e15542b8829109c2136c5f186418d3a1a3c32084208b2b15c42ca428d8aea0a32149c57505250a3e2ba828e8af715bc2bd45818ade160220ec573083910862b98420883315cc20c441b8ae6106a20fc573083d127e24a849e894312542504b5d807e2d72618c03f186130662898c188393078c62841ab839206aa2d6c02f0b59086e022821a981b01046064331839a0cc20d4c043035106b602181ac866b011419a432d808a0cb2199c045066506be02181ae814300fc05040f3808203ca078c04101e1027e01f809e813700fc04d409d807e0272071c02f01c503b602080ec833f00c40cf431b80660c6a18cc03306310c7e019831e863b00cc18e432180660c825e7c03f179d1f0601887c098f3140464447838a0e1e0a61ec4ff110516662cc8004986b11f420a4bdb867631fa03dc09b00f201ec2784b83954a2cac2358b2c8c432a9458782fb15f5165e2b885250756165c5c18620979f02f45aec07b01392bbe1af83b107552b9e58d82fb15952b865778b5c9507124c3edc41118f11f060288011033d1e565418a5502d22762363c4970a461b1a346cc350d191b1e0d184ae8d3315bc5e746038ab213ec2bec56f0af9169616482c30e01002e3c1800a8b232b64519825b161d08461b28b8a809700b40188206801708440198c8915c2180c3ca804b0016016464281a905c62bb42c886c30d6e1b1c27d855905462d422c8c59105461ce40d187008b23149c2b787db034616443e0869909f61692567c2a9005e00c413647db8e1e156461e460397b600cc644804b00b2002c0d4803100661c8c36787cd0fb60b8c3a482c5092a148c0d18ae7159e0a8c0ee849b1772180c2574bdb805e00c45ed86fa95c308440198c8915c2321c6454b87970e0bfa645c05704aa016414382e30aba0a9c6428c3d04fa2c42643c05704aa0164143855d054e321c36186b50d8e13ec1648b50990f)) (q (ReplayFast.packedGroup 6 0xae42c544c1975a0a3218bc4c1062d07a60ce86531b0e07a40f2802101be09b26f5c369089a10a26f4c2b50b0d34f626684d51a79379e25f8ce09bcb0ffc06880ea9bc700e407d85aa9bc302f46454d3386aa34ca6efc4a3033d041608285aa8a8f141c2a34ddd80260c626edc4e509da08026ecc0c707bd375e05e83d69bab1414278458d88ae163203dc215017601ea337c35f070108be3378534844f08bc2768226841f14741074dd38a12163266ac69d172a33526b6cd6d0baa1a945da4b6b8d26195c250417396d605ca6e8c0b919152dae2e986a296c707743354a07940e2dac1d28b629b9f0df46e6c06d1b99018e031805f0301373605280809b9711fc0c0463b865e18ec2074dc98a5a0f526e3c0bd013937161a68c35822e30d26e1c5b7010231ce1b88318841301bc0588c731b5907fe0ff84e9041106a600d81a89b830d5418e4305860a0d2418c4dbf87260f5a6dec353082936b60588dac9b7701bc0404db983b201a26dbc117017206026dac4bf0a0215126d9c0d301d9352e01e8d4a801300240078068801b001c00680689b630c1c18d4daf86ae043420a4d4386aa350a6d6c379010136662838d9898e304345c8466985420afc3344c53859209f46298be292230ad45cd45bb8b762442633cc6712d52446638843f122116ee21c8c708443116409f8bb6842b085411084f08107020c2dd818c9b57033c12d80dc9b53007c00d831d00ca038a6d3c06100be0c746d2c01f033d0cd6199833500c2006404d4baf80c22eba0c8c1b3030606426d1c379016202126d0c25901fe03726cfc25d031934b605b8d2c9b3b02b46cdc06f00fd17660c185d8800316ac2d385b70b8a00022f4cbad0bd1366612585489b2f0d4418e4d958d3a2e541474bcb979608a21b0c0c307ad0c3627e830d06c20e1a6c9c64918820a3a6c8c3590a82363e06483dc9b1b049c0918020821700e408589ca9b171394274822c9b130c1418e410b807a27fc0858331821a0d34076801d0659072e4f282fb13cd042e01d89e1007a27fc19881cb021615b20e5c0ed0662006c2b681ad839606b22d6c1070b5907b60f682969b0f142c18a84a8873b144c10340c1818203241ce4c2b825211346154d8589de10b26c1c3e50841360600d819e986f1084459c6470d4618422c0cc37087616022a6c8b30b1d152e2a684e50a9535fe28283cb0a8530be24b8c2e9afb15ec5e88bb0831f06fc0c74d7b821603c25adc50d040922de5ad88b716f135e65f184db051935de32b86448c3b187432c4d7586aa0c826b9c3290c221a8430f83a89ae312cc11985329adf06140d44d6d85ba2e726b5c19d0a1a08026b4c1171acf031c0c04d6581be09aa6b1c55d054a15f26b0c4ab16f933862868ce09abf2fb42984cf3887e33ca6aec10d01d90e8e27284eb07390e6e1d184e70735356e0f6829a9ab30094058859c98b313a4277839e88d7099407141a788d62de20c7c03b0052060c62c81a70b62175c2ce84bb031d345e0318d169aaf045c0c04d5388c6354a660c44d19810d3e1a783329aab1394275839e9aa701940c04d518a5a2ea26a7c60b05fd316601484b7096a31626a6c06700be0f726a5c33f0b55303e033824c974b2e946078d4989ee1574153857c9a8f139c27782009a8b06f4014803901f20cba2efc5130741000606e800100fd16ee2ef85ba9a87128c18e45c18b6a170204cc06d013101d603a80b7013935062ba8d3f0caa1a845f14d3f8aa634f65f18b97051934ee0e7819e9a73093c13e825e99bb10d466e4d378ab610fc2bf4d35818a2f02616c033185934ce25183209a63114c6564d2f899a2f8a514cc7d09391786013802b005228a225ec5a90bc212f2696c0750135086e1a4821a831b060c0c64399863a0e62695c17b1a532f8c693cb9f08e1349608480f09a4702e404f49338d162e1449945cf81ba17142e749338b2a24ca4ebc16913ad344e1638d129a4307ac6784d1f85722eda68ec4fd19ed346e2dc85c89a330944150828e9a2f01741264d1586c60e1a689c0e91a1d32861588ca09a230bdc13a4d0f84fa093c13a429d83d60a7464c4d0d83ce0ab414b4d0b8d462e4a684c11f05820a8c2a84d078c8e1a8c6804d0585ba2e4a681c4e10525340616c8b9299ff0b7c2938be299fb156c2bf4cfb83c6081267cc1e3045933de18884a099eb06741364cb9855632e414c4cf38ab615ea678c2ab052d0a661558298974b0a9c5d24cef839e093214ec13f053933b61f1841a99d715ec5ef8b9299d3142c2524ce789ba1062672c5251769160627f858099c703a4194840499c306742534cdf892e19f266ec6511725336e2ae857e99b3025c294820e84f3094c13c4aef812e14a45774c0b87c2302a66bc4ef0409309e0748c2699ab094c1474cd3821a03c2668c1cb035d333e1568b98999b0ebc2384a7994f2058c5034ccb821203b265ec5250b2a0ec465e8aee99930674663c50d0951331627f857b0d161a6c3134cc3825230aa660c369195932fe0948cba997b059c2384cbb86d21134215446f8ab610242bf868d08dd32e614d81eb05d1315e62b83c0996f1a742cf857a996b13ec2ac857a996701e40504cb183ce0a5a657c19704012e361f18b8c8c9b156c204864d08dd32b6289808f073d329632386a3194932a62b1867c971b156c21c867f171a) (ReplayFast.packedGroup 6 0x1a722ecc1b30bb1388e5828a2d07e62bfa331c2f3162116be2b9866307ca16ba614c2b1089e30a25d8c3e5176135ae6fd8c7d196934760f18243056635aa148c2d9052131761248c5c99ef157c67b4cf98abe347263fc55b18fd1ee62af87b899bf13dc71142b1856204a414d4aef8c3e2bba337c4fd0cdd138e66f84e2864b10e42218916812b090c67c409386be0ecc28d83ab0752024c04a83249d9b0d5c1eb4c1d811e3072765c3cb073e0e6c6aa83671b8235fa764c0e914cd3b1e16982928a131424254466f862219ba74bce29089a3a5a51dc3ed14753b1602e83d68cdf0ec43374ec3887a24ba760c51b076a14c2554c5170a6127c6554816313e1307e27c8c1e9d7f05ec23945478486151a210cb9517ea108232fc5070cbd3af61da85349d7714642984d71876a24aa681cce11ae235aa210cd030841397627f8e5c9d7315d429381dd0ca9325664a8be29af335e42ca4b9781d225222ccc5111bd10a461488b9717250c9619285988c0b310435286050c8e0f945f184d908413ace2938eb29d0f094c16a8e869d6f078c1154eb589ce13ac2a241ef83de07dc2784eb38a4a203a758c0d51c153abe1e5854a96c7149c5b14ead81120dac1cf4b5b83ce2d6a6edc09713e934be69e869889af0f8c26b4cb7801e376a1b0c35906c1135e21c8d2f099e135c65b4e979d2e048a755c4431bbd36be28c8dae9d53303465d4e7f889a39fa753c4f70af5376e02780e298bb07446ed8c5c9bbf14646ef4ea583c635aa697c56f0cf619f434e86911a5d3a8e12882629d4317a41314e9f8c86106274ec4ed04093a6e28382029a5f34bc2bd4e998a0e081274bc4ed182d177e22685de9d2b13d432a4e9381720272748c91f12760ecc4ba4c7f888631fa5c7c2e5163d0dbe1618b8e86db13bc1b6836f00960082747c44f12213506292835f1a81199628f86649d1b0f8c745c11f1a0e106a741ce8310660a9c4744e8994862ddc1f98b5887b70f6c70a4ce797ea339a2abc5710aad3a1e69e8df69cf715d45ca8e7a9d0b14ac5e24d7987b62ec269fc6011af1155e69f85570cfa31046bcc69f1af134fe26f8d3e9d070a8c150885e983714ac60d4e81965a2c941f98a329beb14ac6fa4e7f811e055a14cc1290531303e0308c0e9cfb0aac6154c29825230a273dc5530cf539e61f084d09cef090c73ac1e3182d2f2615981e71792194c0cb8cd89ce70d441904ced83c6194a5d9c4311765193e3278bf519d9383e11b8e0e8a3b08dc28e8534895300cc01884a89ce305ec163830097570f8c5d54e6f879639aa67cc1e319f2382403a8185040539b609481eb0cc139ae1b48d309cd317c434b4e678a560ba2662c2e91a1919e6221843912351346151856f057a094c26886790af91a06129855b0d010ee62ad843919890c3e18783b9070139962ad856f1cc70f8466f455389be154c146468187c21a02730c3450b5533c61748cf09cbf0ba470b4e5d86be195272cc2a30ab610e42bf868b175a1a6c1518e589cb713bc1014e5988722e2272bc129199d39561568dee9ca70aac6f74e51819e0372727c02700560fea726ce490c0a191c725c11f1c29392608f8e47858234622f7c6310bdd39161d9866e9c870dbc1b68021032e09a2720c3f3158138fe159808f18b2305a71ec15d04e9187630e8d15886e345271dc15d05fd38de28d8e369c730c741cd458d8a1e163271bc3b30a61178e1728e08895f08342f184ae9c5f114c0478e311c5d38d606a80e29c670d4c18c441f886e107a31bc3290c6e2f52718c2b302fa038470c4e2f8a2613b46aa839d0096066c5de418983ca0622716c4e709de081a715c07502ad38a6018802d03fd389e09580d502b538966648ce106aa0c62711c4f909ea2492709c4371c252bde17c8af69c430d7c1c34e1f826a081a70ec197040d386e45a82370fe53866229808f02b5385e1548cb09c2b0f8c1b28420983f146c60f4d859b0a0a6a709c55f0622384c20fc3e306c6107a2e0c5c1013128c61fa8a309c2735dc25040ed90ea03b4708c0e104d5383e28e8532860f0c1c18c43bf809218a41df4e0d82ba2a6a705c11301c538261148c310461381e00c809c8feb0b2c16387f49c0b0e6c1cf803317e5164e16785929c070b245f24e018a0e15226ffc1dd04a6068c139820d0bca17da657c1e5195d136e5c28bad17c6136c5dc4309861210aa6fec4db17c537ee27d8559093d363622484279bf636342134dfb86da10922efc369011e177a0c4c19703112ef61e68bbc9bf3141c0f382009bef0a8c2be868b175a0b0c5dc84db0d31130634584db098137d60f1850709e137ce2be8df197be34126f7c449198505ce293809702e62f8a69dc513073a34ec1024de58ada121c2a54c6f87a231ba332c5710cc9377e27b8cb69b5f13dc34c40838366020a61dc431187511be21f846e83d30acc0f44d738a4a35ca69fc4d71a7d2eae2af8baa9b5703ec6f24d9f81fe36aa6c4c1b31b3d31762838c5c8cff10e433f4d6f83a6377a2c6c2b70b19041e0838db2985f11ec6d7418d83660632235c11108d52f562908c2e8133029404c41c7838e35ba085c03702150d261a48d888c0f0b543038bd48ccb125c3328c00996f32dc5f14cd997e6048414d4c498d42179466c4123811e0da421583a109e2048c0938315189137b61218cfa9b0f))) (q (q (ReplayFast.packedGroup 6 0x314a31ec4f5005e00c40198a25145e098424d829f0a6608cc71444cb8702380c157cf1d0e35016e02d842f09e6157c1c084fb196a1a2c5c28783055e380c36982a719061c4a157c3810e2a0b24675405b8f0613cc02d84fb0abe0e0401680310066078c31e82af09960a9c289839b0afa080c1d083af0d2608cc1b4864b0db6146429a46db8abe1ea4771877c8c7b016c279838100660c442218c7f0d162e1431e86f3054e2c841568d010e7d18f602d8c7f0d162e14017803309e60c442218a3919f20e0402b80591c060a1c369825b1625132e265875f096a1d62265c4fb0abe0e0476d82af054e15f4349868b0c961a6c5c287830996144c3af8e030e0d132e3c181e3070200b40188203046614cc265875e8a67146429944cb805a00cc1cd83a106d20ebc1ae853917161ea2157c55f005a00cc36d851307420da43738ee30dbd016e3c184f30932016402d84cb055e3c743ea42af855e155e78e86f4855f0abc2ab82a10f99155e15783810f0613cc2af802f1e3a1f7c3a184f5096a0b0c12885571a7e18f424e83eb07ce2902157c78309e6015c02c8287055e00bc01987df0e3612d413e8b1714622c52375c5031b0d13ce2798f1f0dd513ce78f84f31b263c743e44d93870235243458b851c061c3a663c2c91bbd30f601c8c3c98ab1e0c78e87de8efb1e0c3be44f38f061f1a254c4f309f613dc25487c694a305a452b49d79502275c5284a218ab639e23e6cf1d0e851da66c9841a8e47156c27b88f68df72ac47208a2087033c741c04599889e329a158c1eb05610e062cc86fb0fce015c02a80310066016402d8381198e31521c0c723054e1e0c3f08d490d162eb4349861b09ee078c016803104fa0b1c601823303fe080c15685130e921da45dc84431db60c441c045998f9a16643f347cd9e3e1f340f18acf0e920a8c01880330566194c59283110ed12f4e1948bd2855f0abc78d4f218a1612a278fc50d09513c7615c8f1a9a5f0b6412882a51a5d3c6e0f1851100953c66021803f09de13ac1184f17859e0b044034f158872210a789c2530525087610e809a9e230cec1974f0f867e0cba610c0bb184130b60ec8c2c9e1b32e4172429185222572785c47d1aad3c260848180820b0cf408243fb87c20fea5a8c4fb0ab22d42783c10917213c160698d5c9a97070c6a54c21843a3082781c0af1b353c061be80849dff01b403f4efd88f6105277dc0a301393be605885a69def08743434003800601fa0d2c1b704de06926ffc03f008608c2168c52305a237fa77ac06500ce0a1a5b5c4fb0ab22dac65a4ef387fe18ea769c2a111fd3b2e15382a3107939ae2b584929ad3121c6b44c039806180a12fc251054a097a647c1330535312e27484ed0a892fee27b8bfa96df0b3411b8afc96cb0a8c2c14b4f898e13240344a0b96de282c1d28b648e6b283453e81631591112e39a844b007e0114395874196e62da41d28a0e8e6b00fc22587410e6a01041d78ed31d951d0623185848e670d7c6b94703887e1cd2225c44b0b0b013c02984148a0b0f5c1ee85051895112e23d84750e061cac64787330e5e112c3a284431cd61ca2225c0450026014c22584450b0a1ca418c87370a060c443a083b3169e3a56194854c991f1c0c23a8439086e1d1464787288e071cac23d84751d2a1cbc07487029de3058c55a8abb874a2aea74ac045007e01045368a731cd30e944e34dfd9cd2098a2ffc2c90bfd05ce16f81728cdf0ffc53f42f385f20bcc58f4605887a19ba13cc2d304f10a4e1f2860508420a4c34e8dfc9c8b39143504ca987c632a21c4c4951d290e0e1c484d3070533e663f8c7d19f13bbe2ac8df69ddb0b545f24eeb89ee15f2774ca5f02c627aa5ecc52117b13b9e2aa854f054613061618d3d1a5e13042be45d9807617626f6c5071bd93b962d08ebe945313ec5148edc9dc713ec47b4edb9db61ee2770caff09362b4a76ec43919691a6615182c30d313b6e63e8c7e9d972dcc2438aca916722cc5d94e458cae1ee26bec11b1971342629285270ff133365c28d00992313ec6794bef885a11e42154bd19716191c68549c5862227125e2c3cb1921173e06680f50b9d1876188861d19f123d627a8443062223d463f4ba782362e8247cc5190cfe1a742c748f787c610e46be48f597de39121c0c52f09c20e02466c513119923b608d841e91cb1a5468448db89ee33ca20fc41f17a231fa466ce2f17912306229808f106f144c76548018a0a306a39cc4bf0a9515362a6873911c91cee31386470d46163a2a6c54d11ee31440bd88c111f23b7421e86a30b422e9c46647398a9a23dc2bdc455194d15362a688e50af634dc34a85a102f610fc76d88c10e72236c6668cc08e7315344728d370d161a6c400457b8a9a23940bd843f1db6230439c873b054e20dc0f488ed196a1a2c34d857b11b620065d988cc8af713ec66083af0af5153676d88c10ab61cec47c8b8d11b6233430885250d421a74325859f1cd60ebc1e588f509ee352428e854d106e200414f8e2f17893b7e25f85429dbb18444664edb98fe1a2c5c288cd0c2223e276cc237183d3b5e1d78cc097cf2f9c5c9457b8ab215ec346847098b7141c62d4ed5874a29da6dcc3591b713b4e507816314fd11b61d8846c9d9b0ec41b88463081210f45ba8b6f175e3b32768c24f0ac619ea767cbe30cfe) (ReplayFast.packedGroup 6 0x1bce2e48508800f001c5a746e7800e2332370c0071b191b7e0038bc88db7001c72146d3800e2ef2213c007084d1b3e0038c6e8d97001c66c41e9800e07a2091c00702451b260038a828d87001c3ed46bf800e318a333c0070ccd1aee0038bf28d73001c5e34021800e0082034c00700d11ade098812f1bda0ba235ac1a30d691a3e2ac868e8d6b2f645f88594839b06bc66881cd0ad911b6292858f173e11b2359c00706ae310a344cbd702de059c52c40958a0e0252270c03d09c119de2b98ca8820b00f408246638ab228a22ecc0290bb119362af8ee28c7b156c47b40598766016231bc4fb1ddd097e2ae825e8a43148431b461d89fa1872307c4fd1c25142607a85088bff033c6d0421d8176087204ac52b0129142e2858e9689af156c26b45a58556328a2cec56f1cb9161e16f8dda86db139c1b64557856638ba26dc2c909b5153e21f864c83af001c1ad81d718c5142606680dc89c302d478844df8b3e2e541288d6309aa0a32253c4e109be15cc1f18ca91d3d0ff653e816914190fe60af89c6873310c421f87ae85630ac42ff876b0f0e155c3de42b187f233042538399056216741fe8509008a00fc0208e6914d914261da85090ec10ff62ce84a707320ac41da876107fa1426375843f0ec90ff6027804d007e161c0c0817b13b10ac602983fd002617fc18d83990b4a167425383f9012e1aec284843f0eca0ac439482d90b2a1a8c2d0854f07da3afa2a7c04f009a010453481630a9d17fe66083f88b4b00fc22f8a028b3b129c1cc8557876210f4284454f83022aba284c03f008216721ccc3fd094e004c02987750a121e141cc874d063610f4027804d0aae06042a7455786221dd22a7c03f00822ac44fc816314d50e661fc801300a60da428783988a13169434e859f19210ff625383f907fa155c28486e10aba169434e859f190a153a2d2cc330ef116765398a010b0f013c02680450b39155e2ab83710b0d16760c08ef08b0f004c712455787f214242a7ccc10e99142625383fd087e013c0268181008a00fc0bd8ab515762762279c0970b2d132e094842a87fb129c265804f009a06040bd845f07f9132e2228784894f1dc422f84a709520ff2253c4f3007e01044e4804513fa013c029878d082a0ffc50343f9807e010422e83f9094e1e743b884a907fa132c2ca869d17ea13cc4e4815d1c2913ce022804102c629bc1d28a74899700fc02084bb82ce05944e444a9809e01340c044a7809e01340c084a70ede05ec1fe44a782f610c456243fd808a00fc55e89db074a2ada1fcc45d0f7a1ed43c38431008a00fc50543eb807e01041d4ca0f0d1229fa1b5c6271aee1ee2180c0b917810bbe622867680f32f3c04f809d07ba0f5c03c852b1ba90b8e0038db884eb07441328d8108d5067e01280a50b39063e0bd8d2717c9061e0138025131d01661af851b0751015e02b8aad05de2a8202bc2fb0cc5015625a854c80970ff42a783f8806707fc1028187033d00be0038bbd195900b628084bf094d008e003804118f5002e00c836b1d5a365c1d040078016008c02a8059049a001c1598e28800f00b400587e10046001c02a8059049a00ba018c13f160d00be01680230d9e00bc3f38d490d162eb4334818f0e91001e00586f300461acc11b805500b20934003809b0dbe025c4f2400b801600be011805500b20ae47148273049900b6011805500b209d41268057005e09d4011805500620164016824d15a500b601682750fbe08dc025402f805a09d43ef804b046e00b413a87df0096008c02a802f006200cc02c824d059a28b417186f504ba096c17e8f1f0c1e1f2432584f51dc214ca171c02300aa016413a824d009600b43ef8b6f159e0b8a13ac27504e6002a13ac04b0a4e00b414f82b904ea0774303871a84eb00b43d6404b805a008c365804b060209ce28185868097012c011802d0d96008c02a8059056a09ca025c02d00461b2c35982750d92140c1f5829f0046012c0f382a10d6d0fae011802d0d961424361803306022c941888c5f0d710c06011802d05721b2a13ac02300aa0164296824d005a1b2c02bc2b91c5100b601683010ab6008c01982750d6e1ad412982d509ae177c35f402d8602015c296802300aa00b401880590a26079c126820286030c0413ac2cd04e90ef63458b8517c909d602b852d0ab609d46d743818d3a167c63f430180ae008c35c82af98fe1a2c5c28c2484eb0a7c011805500b209ce1268e2880af015c2bb800b8a0e002a02bc0230d92149c02b868b170a0b345f1405798fe015c3af8edd0f5200cc2ef418f855a38a206dcc2517be3a9a02bc7c71e421d7a011c381005e00b401180310066015c12a81e30f0633245678f1d0b4a036c38d87df0f921d0c701851909ea094c350869f0d4a195c32585f50b460acc1ce8e2904ce1d8c119827b19ee1ee429a830104e609d425d83bd01ee176206dc057159e1e0c1c0855b0952036c39f8df70e29036e02b8381159e16940198cc903c6036c3458b851c061c0438782a3056600bc0188e2904ce08cc13d8c0281b7156c01680311dd631fc14f82a3073a1c9a02dc2a31d0d015e02d84f300ae01641438c5509961a8434f869d0cae192c2f685f5055e155c1c084f50a32157c24a8571041600b40188033049e09f42ff8ed10c7a0fac06d8ad5093a26840c7825d015e)) (q (ReplayFast.packedGroup 6 0x2a040b189ce8c6318c40b6816102d62702318c9d702be05744e146178c62185c0ae89c88c632a1430b89da8c5b18b431889b506ea26b2318c37906fa2d62317c9e5151605a452e462d96a626c41bf8b7088030f942008bb08c3b15745c04195823e3c4a0c9c48d0912045406382e2808f0a9c69b40038a1217242dc85dd032a064c02380028003009c000432d8172381c196461981860d446df40c9819215041ac83d8835706140d5804306aa128c0f786bb1b61130612882a10aba1302201cc4d05fe03dc08184028c2f057c528460387c2338a2f8c0e50f2a05740b189d08bdf208c129882a8bd302ec034459d964a39cc59541a7834e2dca24fc55f093d163627484e51bfd088e1118bcf09e10a962ae82a51d0d162e16c811f19b9160e6928a66851b0944150828c88e311c434685828b1304cc54e456199aa3bb22a8c05d050d14a616482a304a6136c69e868b16c913f60ea81d103fd137e0668da089bb02946cd44d9804a02bc19744c581f60cf41ff840e89430b245c38d0488770a9426f4419993a342a1fdc1131b790e1e0e78268862f342c323857108620f8c20c84d909ba2f8c154ced10d3902361548ccf03ce33d4286819d1c3d012e0478e2d195900be27e802f07f6012c3178029062e12cc04683870876184435088c10cae37ec3aa443b8056198c3b943878c5e23043b3408d87f6012c046431787f6012c18b808d811a1f1218bc3fb00960c5c1c1c3cb1afe13ac69843178c5e1d54046c4fb0ab2128432c8631070d012e317804b054e023401684bf062e338436c431788a60f2c7578d7f03ea3552046c6af0eba07a4378404b8c5e1314229804b011a0e0c18b84bf0a510e0e012855b087210ec31981e9011e17c437889a307060ab439e4529978a3abc333856c811b014402786af097e15b467082868097101c025802d097e02345c686b0809700ac0138439009618ac34d82110ef50236208841308a60f2c7578d7f039e35540468068898b10e41f1856087f7156c21c843b11363a9a15bc99313660ffc4d7429983a20a1a0cdc3d3110500be15b84fd098a14a41fd829f054615440178e570e8d00be0cd84490ab600bc27f8c0505760b2414c86fe8aa3156c35587310dca1b9c686874f057613fc60287b087f7156c01580270aa233f4348862d1c9e0fec3968ee70f3115462ad802b004e16241fd862d0aa116263c48e530dc514a62ad82a70aa200a401385288aa31a4467e44c58b121314221874f0aa21cc401282ad011e269a2a8c55b0d56180c3cf81e90dca0b042f444c5856e39542c585510b1a156c3018617098a16741c185ed0d22358c27f87668bd30e0c2f485ee8c2f110c3aa45ef870609442f6828d0d2213546b1459d88861b62262c0250052009c1598ce1033a38944cc8a27098a130c009808b01c201a22c6c51f0ab61a6474384ff0e0915462c682c318021a745ca859f0aa2046c65d458d8ab61e641f084d10e41162e217855b08861c941b4858b19061d1a2c5c4f7183a1cf22c4c42f053e0a8c1538443005e1d3c35586e50dce1cc2017c02f033737bc36a402f804a00a472b87250d520da4718808f005e066c4cd44fd8af613f22b0c74b0ece1c142aac2c91af1154e22a86ea89fb0adc3c087930e3213f467287e489fb0f84194869f0c6a2faa20fc0e9180e2ed2138c63507c23994138840485b70b6c35a4387887210ea1c1c029004e0a9475142b787060adc3d2841f0b121f4a1c1c41f05721f4a15bc41f0fa60adc21884370f6e11443ab42b7856e1bb41c387bf0ac2107c3e983830eae115c28785530a9a0944014802707c6393c31985f104c60a7c2c54387883e1f4c1c1875708ae154c2a682b70dda094401480271ba60a7c1f185631c9e17bc1314383856e1bb4012802b06c60e0c1c386190c5a0f8c2b18e4e8707107c3e984fd1a3e1efa15bc41f0fa60094015858d056e1d5c2aa87bf1ba611543db859d07060eec13987d08b3b107c3e982b70aaa1efc6e984550f6e185c34d8bb30eed155620f87d30b1a1d5c01280290c39154e20f8ca10fa510ee1f18e4e883f1ab4014802b004e107c3db843b0eae156c21f8b6b0f7e07a437682a71a6e1a44294c62d0bda393c2aa82628877107c3db877709fe1104387861b0d2633ca20fc6ad0a52153421d829f054e1bb46678e550dce046c3d2841f0ead10ee21d87570a5215340128e55055a023c22987a50872268a21dc5290a9a180c3df85530dda15743bb84ff0afa1a4c30d870f08761c522a9c0290552067456c45298ab60a8c30187bf0e0e1b1433486ed057e07743bb85290d5a1c6c2a987130d26167438847138c061efc35687128e370a8c30187bf0cd21bb43568c410d2e1c4e2be84ff0e2307a43ab4669854600a4013855d0cd2094475047078052009c388854d05461c4c376855d04a237f438347138e22153415186030f7e00940148027033a0acc3898999029a289a301c4fb0c0631f425047138d5a00a40f4819d0eae110c56b47118e221bb43ec87130e2b39543d247138eee0aa43568bfd0dce1d5a388c0290aba0a9c38386910bda34e43884707854e15742bf857d1dd613fc3e887571d0a1c1a387c02500563882317c55b08720f8c727862f0c36009401584ff1a291286014802b0ab21282383c4390f491c0615382a310551bd66c4825d0bba) (q (ReplayFast.packedGroup 6 0x19c63388e0e93273bd42b646778d3e1a74673867693130f844c4498f8342024411349898ac60a424bac2530cf923de273842a919b14ac1218e008e7b0b0c6ca8be2833f136c13e8d4e806f00dc0cf44e789ce13ac2a143ef8e7a2bf2179c3ef05e62aaa460c6b50d76287a45fc1b703822b7a44dc747014a2772441c1c103862c323f3c06500ba0f723f2cc8703c62f2a0d3c1a715951f6e3bb87da8fc30d44183407180de01c44c6453f8fc22a5a03dcbcf0a7e14f403d47e1961226dc5228b33163617fc68d8f028fbf031c5e043ef85e60fba3edc9f5151e05a453247d9887e10f43b2471584260b9a179c7d90e2a2932176c2f315f60bb457e47d982c2057453247d581d2107c1f88a188fa727d4532816315551e7e190831f00ce36923c6c3f5147919ee1a3833f16c119065bb8a7d07fe2d9a1f7ca8502d6295a1b0c3e506ca30da170c43f1d850a4e52a8ab507fe2b02148c251054239ea04acb9b0129065e1608878812b0a4466180948143156c7754095814202541488293032e0b8422f8b3285c31e7c73f8cc11bc230343ca4197929e23a44bc897505862f9434e819705272cc41728640832f23a42ba83e105ca229c5a2898904a60fbc33d40a188be0a4c5bd40958522330c0508361012a23ac47485930d3a167c65a88e31bce3a0c66d8832812b0d84148809506c20a4474182a308be0b82050c19706c20a4404ac45f084e005c172809501421e3447588cb0b0e1ff23c6c2c11639065e1b08e830522117c1708427032e0794329879e85c3141c2138017031232bc1218c3105c21e323cfc2a3088622fa3b1c2850f3d0f3e1e783c900d1119e0328ec486c30a44661846706c2117c597436188ce0a4432082e71d0a14ac1218ded0cbe0d84700464195920bb45a4446788be0a4a148c773052216ec60c808f02b6055c3b18125020e30c41d4445b86ca19042ca42939596119c5bc42918ee60a4c148845b0862237a22dc2910526116c218896b05862e4c44e869f0c6a2e5c605445b88622522149c291087e1dca148c29308b60a4c3e9829111d11f4e63b87d305260b0c5c7445b88b62cba149c2930faa0a8c4a7895d12f20f941618d7912751dce22d8b7a85271f54151894f12ba25e416188a70ee6094c0ab811b05251f5647588e90fa72e3446b47d185ca2d2a3e6c8cf076223123e4c9db02de295a03cc0bd00f11f1e47382c312ed1f165b48b7f09562bd23dfc7bf153602bc4ca47bf816602b44ce47b786ae375a3aac3530ea90a4614889788f5b2d9c6b08af2848b091412380688f53092412580688f4b10c43ab454989ce13ac2a4467f8cfe304c5e8479d886a1e723cfc28300d11e765fb8bf90afd128613e84a08f330b2418b439f843e0b9a05dc0bb16ba08521b3c367073d1e56172868886cf0d9c71c42138426087c278416d8f2a1e640b5816d13951e664e9816f149d1e564fb8a6702d22a423c9c52d1a991d5e08f87568f1b24ec4bc85871035063e5a48a7d02de2832044c2cf031d002e044800a8dcf0acc3734095802e02523c4c0b11e011d8666887608f0702bc0424419886210620cac2d503291b1607a86c48d6b03f435a47818212311a091c50d02451b7e2ae8d2e8d97144c36f44ef89de1b2a3beca0d1592057c54a477b8a9a12d4478473d8e7a2cfa3bbc2cb1e2d1cb601e872c87330e643dd84390f390bc606383dc80af015c1784773994e023c2dd476994fe2a5c0b48a0e8ecf029c05989e289cb2f945f68532845313942748228847f090411f80688ec704a422d4761838e09a23afcbdb15951d7646782a1109d1d6605780b116051d5e1f18768845f13dc1178eea8c2f185c54b475586ae0e6a3a7cee915491d2e52e816515f91d261128c968e8f029c056898c8d631ac455f4743820e059a287c39b0a1e11141cf836706391cfe34189ae840b144c102473d8a5e2d32372ca05152605a453b43fd87fa2a52310c6210dc912b62568a8714b205ac55644ad895a2a440b28a4e895b05842564725960e28b41fa8afe8dc71b8c39289d302c6293a107c237041d1c960af815d13951c1652d8e0d151117c63828a8a87f31c942f883f90f291cc621184588e5b00e4536472795362a8c17a8a9e8e4b17c452541fb975e355a0f8c1f103f613c2390c4e719ad1c6e2728e9c82570d34199400d8a260e7a004c009001a04aa318c4e71cb507e60a981f902a9059e0b389d70c6227340b78a468e2b05740b28a8e8e270494010419f833e16fc04c46f180721bc2388c037138d1c3e05c8f088e0f2a744f2816314b91c1654e815d14b91bfe1dd83b50e991a2634489f7155a058c53342318db208c2378c03713811bb605880a5140918ce4d88eff140901fe6d1807f00da27ea2f4c03f0bd1059e318863302ce05944df46e5953a2bec17b8af8850309bc14046e3950e27740b48a588d6328140b18a76816f00fc05b80688d571ac435589b88a7305f40bf80688a6f14e4266853685e32be454e82f115f91886119862105f20bd455046bb81fa1aea36ccbbf04d91b560dd86828d8b033407546bb820203d452946b581ee040c50b46b182c6059c50a46af807a3c3a356c225038d1aae0b289ba8d531434252468d822e36f2104c341041119a601d803713a9198e57181b515f119660e28e6085bf0b7c16e87f088330f8c20c46339492) (ReplayFast.packedGroup 6 0x5c0f382ad1ab6144c09284f1011e30ac18a84ef03da30642b0878102b60e3c1c6835d1862194c0c28199018230643c0808f055a056c22b842f0576046c0bd8213083a24ec5e8893c883b107432386a30d2a1654430896f0d1e25e2109c08f055a215c4ae895f0ac60a9c6d784e2818330643c0808f018221d41b886691446265c5598a99157e2a841a081b701fe084a2b0c2ad185600840f386530332356c2898017183230c409284f1062a13bc3aa808f055a144c60c8713026615823aacc19011e0ab41c68d9102b634d46b4856c8e27056c1b38065188d158622e83a889df0ab46ad8c1903ce194c0cc808f018204e407181111b52382c1cd8d910ad90c5615680c118560c5470c8e0b074711842b04315855a079c329802108a6306400f81cf011e05f429c86d30736350c04784530eaa264a109c6ed0d0504961568021183207b410f8cc4818304846674021999e023c15681e71a7613bc5f086531832073c289802104263262010c121024a0304010853d074503062778d17049a038c06280c102a20c5438944198576106241bc44317fd20261e98d988ebf0ee4424467d80a63772328c2c111c1182e1748e67045515ee1f182cf1af1148e02086e28707023c1c184bf08a620da257c523034612ba2b7c9e104de272a2b0c22309190ae615c827289b7117c6f540a185460282267c4f91c6d133612882a10586146413e84db0ac226743058e3a8843047c1f184208833046c20c42b5856a13342bd890c899b243c1f4c87d07d2166445e43e990fa0b74328884085bb0b742b7855d049e0a9c13e8df10afa15fc26684cf17c61a7c2f6867d07d209823abc2dd18923392328c2b51ca62e3448345998ab6016a245c03709150c5e21d869d17250ad64848317056a243c1678651121a3a3c483843107c6106474585988ca3243c32889071cda22f41518ccd0d1634da328c90f059e10d42c58b930ca216666be88bc856b2424487880919fe1a745fa82b5117a16644868e57199e241c08d843518291666484890f056a22f44048cff0d3a2fd4614875f120d0c5e4878841062e2434153890902f6128443e4317862e14a62178ca6862f210418b82a104a216641608756862f328445e42b590fa0c5c15082a31082243415a8910862f136c34583171a6e243218bcca7056b10bc16a8529121a0ad442083170b310ad6294890d056a16662cc8906856b14a448682b504e6242c701869d17ea1d7e5d989008e7b046c39e45438d3e341220dc475006d036e224841b006e150c23a842f19a6036c22986811846252c48788ed0ebd1a062ad8cc681b710bc22980db110e0ee444f40db8ab6036a2a1c41b006e112423a8cd3078e308c4a38b8d12ad0af615e89ba89c727a44d28b29164601b44cc441b8446104c20887a9044612042a5856b08ea2b9a206c2e900ad10061948400881735ec3444405820e35ec13543238a0e150a15bc2a710850a7617588cc8447088c01b829d056e124417282eb9bea2f3c0e442b7806e0a7423b88cc853b088c39d82eb04ef1ddc5a54223806e1cec2488cc50a560a7428382ad0486088c4db8df882eb125c2714171855609aa09ec2a3054e20e201bc4550892106c340896b11121a7c34e85f5006e237c4b582cf1292262442c82b3113a0b941298b97155a344458f403788aa112420d868112d62224229891912ce25ac4a483e10d46174c34f86350bea1a8432582cf09f2146444e8b971a26107c2028859081a102c19182ab1972046c09e8c0d02e205d415b8a5f14ce0bdc17c82e904ee139460f820b037200da444c61112691a0620d844908a61a0447d86810836112421788890d3a167c4da4889859e380c2ca888891f7245c63f82cf12651a0620d88fb0d0124164b184b31db51a0622488e105460b04217889f0d02252a47dc4490836114c48d8c7f0d2217d439d84910892227c4a58d1310b632e460689b88e771124230441b88a61154217841b120a24ac39d83e3059e19dc74588fa8cef19dc313492b92560f8c1678e8b137e230a495c363059e2f4239dce8d118919de32386a317c9155628c873a883724142298455085e15545c6888512560b1c68283e30cee1a7465c8bf50236106a2aac90508aa10bc1f186270c8e1a8c1dc8c250aaa0f1a482c45508a610bc4e0892f125a156c753868b0d36084448249c188aa0ee431386430c6a22e44ac89810c06251233bc3e30a3226fc4428677108d26fe28c8ece8c1f062c30749bb85461a024dccde1075126de5df8eb68d1f0a9c34745559c0615544a14677849e19dc5da49b58ab63a9a274c4e909da150a2a3c52b0a8d1a1e05d868693630b1c5ce49af8dc63bdc256499986822662297c3450a5d226e03e889a8fc3094c763436f85460dba140c0f905011ede23d87b687170e2c3f04209804e0822091c44d02450a060db8280935b04246b3499986f202c46d68c650789218e423831110c5154631c8550917f0e944cc44b1879e12c2331c8bf0cc5268e5988b2d08ca2caa4d0c1b90d5d23061f98b368d771d1c44d8996896313a425846b58d6a1aec46080fb142514be29783c487470c541d1499d859231b45da45518686103a288c1e70a221c6c39084f085e30d44178405f80be1542019c5130065266e1d88d7093330cec62b49958a023b7a15fc4470dd5083e0ee82bf041d))))) (q (q (q (ReplayFast.packedGroup 6 0x4b44e98071131a00444f3804313c2004c029805f04aa09944ef831906e2020a02fccb700bb00444f3804313c201044e5804f137a1bd44ef805d0532004c029831d053e33d202ec03b13ba017412a805e80bb01044e5804313c21bd44ef805d0f81017e4fd80411396263428485c90b7201fc02f83f31411017e2438584807701044e580f70076017c4ef87c100ca26343a38cb7137a01dc02ec9fb0022279c02e86a880ef01144ff804313c2042c2518a1103720cfc34183710cf9019602f89df03ea0be4001405f80be26f401d8cb680bf010c4f080410dea272a01dc04313c201044e5805f137a00ec3a380b3000607d437a89de8077095402089cb00be26f428485c90b72171401380f7008a27fc02189e10026042c4d08a1100ee277c04085a71a86010c4f081b5000600444f381f5131a01fc032803a810301144ff80130672049203bc2550082272c02f89bd0a1217242ee8043031a278202fc2550082272c07b801113ce01144ff804313c2004c029826513be01dc02f898d031a17642ed83390b6e27ec639808480bf01040bb805e80ef05dc020874700bf04d43714011808601044e5856f01fa004402f80771379017e0a5898d004a03f402289ff0026014c07589dd1136017c19f8339142227ec18c8d431b820dc44ef8499005a020202fc0fd008601044f089cb01f2017c06882f713a604dc4f540eb931a03f402180410ade27840db89cb01f2013c0858143025a27ac4e980d1141e03ac2e682f50006311c23f847d140a28241a18d58829705040a5819113b900460c289df002207f40fa89eb034b0bd4001401184aa00440c289df01fa010c020856f13c206dc4e580f9008a27fc085898d004a06944de86c504b217444f581f3000602bc26c86af067228446b789fa834b095465b419185ee27aa0c2c04104b6095c4de89eb028604ee09b86e281fb03f412a8041139601144ff8a0f07fe282413d804f00a6105465b847d137a277412d82590396277c0f989ea824b350c4fd40fd8082272c02189e101fa04942fc8280824b01144ff8a050676010c020856f0d4e272c50783ff141227840db80f90216138419789dd08fa1c341db870a81fb01144ff804113960ffc5048053009e3bf45074081808627840c1804113960134028856f010226f465b82550322175c2ed85b10b6e06943c1820b01af0934001408184b601de2e786c480cb06cc4ef83f307e227ec50683911a65017e0db826f187901761f9803b8ad62822018c03b1935000e02f803100062a74032805d0c5e02e4087818080cb000c54e805d00be18bc0408a2d00062a7402e805f0c5e02e401880650292355c07e8b0680cb28b40188003153a017402f862f14ba0c0457c8afb09be170c2e485cd00ee000c54e805d14ba017c545862f017200c46db8181160a01946d5832d160101de0188003153a017402f862f14ba2a2c0b58afd06022be41378adf044a31840e38b030eb22b4c0c28d4480bf035c5838003153a00c40968a2d00be27946db80fc80bf035c5838003153a017452e812d145a04bc4cf8125160604c457d80f500ee00c46e783f10b6e2c142e38d5701ba368412a805f15f104960018a9d025a28b406b8b071ad203f61f88b0480ef000c03b8a9c81af000c2c440bf817e355a03bc05d14ba0344066821315150176084805d17222a2a02ec0310e1e3c244f280bf133e01742db84dc80bb017451680311af62be407f8f090212359c58180a30e1e042c01385c70cb201dc6cf8e5116162bec569825502921c942518da6818307fc38d87210fc901760698cca806300c402e80fc810301d44cf405d80ba297406080d7000607b454e40778bfe35ec57c405d806207b402e813b145a01dc3ac822080ef118c02e81d9160e01dc582813b145a2c0c545812516020c840a0899f00de02042db863909890c861be8220824b2c1c03b8b0507da0492110c141133d084e0968a2c83db11e458441d9826604b4516813b960e0fc407ecb0500ef11f4584405d88fe2c22018ca9d0007084c4cf813b02ee01742f8870714ba3784581818500ee3bec01c874b01fa000c09c8b0706fa1a0c06a846b15a606cc3a48ade8007084c4cf817700ba17c438381ed14ba2c246f08b03030a01dc77d803901fa28b400185ab065e16dc2e4850904aa00c42a5835d160e108c09f8afb04ba2b4c3418da306e22bfc3cf841b044100c6516805d14ba03f40bb87070be201dc77d81ed1bc22c0c0c2803900060cbc2e48509042604ec0ec838f06ba00c2001c05d14ba084c09d81770e0e17c46f08b0300ee3bec3a580fd06ba2c1c09f841d161628b4066899f09c603742e484f106e20de42778aff15a60d541908499000513c62dc808489df0dc41bc8d3315fd10760df81b9083a2b4a271cafb036228b412e8ad3071e2c2c0dc841d8d5a2b7a1c7cafb145a097456982550ad6388c25180331a650d76516813b07e215a4582421380ba05dc03a8706827705dc02e85f10c42084c09d899e8427017452e81770e0e17c4310874b027e2c1c6f08b03030a01dc77d803901fa0df434187490cc507b60138025145a04d44cf418586760d04580812584362bfa06bc3f1160d017607980d71516057c4f28015013a017407840fd81ee03f452e80c1820e28b203fc6ed0c661bb403f4021862a0ab4615845d0042) (ReplayFast.packedGroup 6 0x3d40c181b3060601242d388bf0b3618541b9831106ee01cc19586650f9d08863c2850304423c6460d872b05861e1a110c2cf05961b42109c2c30e89082e01f8011008a0104105420f831a011401f8041002207f40b7820b9daa29c20fecb3f074a2cea0c6c18d007e00443c38097119a1b420f8c03f008a105c00880410d62058c1d28a7083b30e942558af0831b0aec0228043007e07643a08b6915ea2dcc0fe877909561a8434e87c50cae167c25f877503e21e1465a855909f612740c6837507061d320c6c18d0ee107c662887b90e9907660ec838308bd076610581f1057207620f8c20b0aa61e1410585530f2e1d943eb82bb03fa1a8461f801300a62f54259854b041e139c22481f1063218b2107c525192a1eba105c45f08c2011415d81fd0d3a167c009805308920c6463c820b196a2d9c3c787a30f85082e00980530632011415d81fd0d3e18d43508c3f0086082c259854b09ce07c431682b50eb61d3457083ed17a507c60f884cb073d082e22182b50eb62f543a641fd986616543bc41f3887e110c3a941ed8d021c2a044c42f011107663f487bb03b21e1445981c70f5d07663eb8c330d42186c00980530eca0c6463c87cb0c0a1e120e5c1fd02a507263f487230f69071e22682b08323046c094836f08950636231804f007e010402984150eda153c2048a78829700fc29140d78a5a0134028820b046e035a075c51b1d7903460ab8eb102b5021e11b86c7095e197426a867080ef158c731403380ba00cc03b8e828067017404382a10dee0344231829f029600cc1ea40d188c6117c02e80870542214c3ae80eb00ba1d7404382a11d9a0342075c44d10da0a8407588468297063402e814b19821d740c88407059e165477286a2831b0174660875d032206345b6419180ba0ec40c8899a831b01740a582cf0eba1494660818d038e266c69541c7831a01740a582cf0eba14940c883b11a55064604382a101a10636232846308be2dca0a5c12510d9021e02e829f1076233c0438e8302f6052c0928525059e34a45f186a30ba6063421e88c4831b233c3a284db00663a1408d8bbb1009061608a828682970ebc66087cc810f017403bc2e5010d017676582a3054e0a7c0a580d1105601dc66080f9075e0174741843f0111052e76583810b2504f604b8ed905de04ee28d835f07660eaa060c08f19820f3460b8cef0739020e2208c850d261a2c34a861f170a168465e405d810e0a9c151882d010e0a9c1518ecb01821fac30880830d4201dc32584f7046e147476b805c81830a8c1538449053e030441681c90a4a184403b86a109ee192c09e813b105d04f66608c091ce904ee15182a7105a1c041d987330a99021e043813b05420b04045884f08920a7c29280c1039201dc5f286a10c96214c09e8847198239d41d78865046635cc2698534827b0ecc3998864827704ec427813b0fde022c0438c69012e020c03b8595179a083a09dc2a1010f23fc41d8087119d03e617383690a261c5473a40c180ea03041208c8d16ba10aa041c29f0106078c1218ded00ea313a041c777010603e4092cecb1da503e67378525054e0a8440288c511a6025c1af85950d42187c74a83ac8107020c045cecb10d9021e43b8ce50d3e17d468988d28107020c0458087013a034407c81e304860b9462740f9859e112417380f9054630e43f540fd8e86055207cc35f10761fbc2ca80970d4227cc2cb898506f63ae2041c0d1053e37b404180fd1076213c43687ef18d2149409280f91d05049604180fd10760a7c6f68c690fde213c09280d081fb0a7c6f680d105463b2c41687eb059a03f474181258892049464b82e7012e27bc4f9837d13150496224829f02ae0564691810705ce05b207ec5250275020e14f8ded01a2020c09282a31d9620b43f58525059a03f4741813b97c61a742cf867281fb0a7c6f683d101fa325c1738c38824b0ebc14f8ded01a220ec427886d0fde31a41af84f281fb112421581570e42092429c40f997c62bbc35040eb88da214a068c29f01a220ec427884710da11341b48e771cde0b0c29287ef1d0610ac08d8be30d4605ec2e982d681a3020c14f82a31d961c04416808f1cee330473787eb1d060b342ca869d0b3e03440918c911069034629e871a810b1c0442340838dee0a8c36b40819e162d1203fc10702b101de09e8868806733042ef8351011e35346c7850b006501c621a811f0bfa2e2432388e480cb0b3c16088c680bf189c4b5405d905a307c415403b87760222008c041007627ac008805d027626f202ec01100ba00ec4f580410dc61a2409f8295141a112c02f40118022279c0268bc1007627ac0a189bd029228340328a0e80bb00ec4f5805d028605244de8a0d141e12a4032c47d00bf0fc4504405d80820a243ca403b80ca0a8c032805f0076277402e8141137a04bc02189e10082272c37a89df033a333c047873719f21ca2032c03b13ba01740a089bd0082272c02f81471222010c4f0801300a61bd44ef819d011e1f2c18d8765062227ea02fc03b13ba01740978141137a051c02189e10082272c37a89df0f82329c02f8ccf0cea1d1202fc03b13ba01740a38a0d194e023c15386f708861b7202ec05d196e263401d89dd00ba0514506805f13f60dfc09689d300e200444f3804313c20954132808313bd017e01d89dd00ba)) (q (ReplayFast.packedGroup 6 0x34242b888031a9213dc3f582110ab631fc3fd857d0fee0a7c06085df008a076c659821b0ffe0e244fb83a7167507b63fc88070eee165434e859f05ce1ff40bd81ed10060ed40f48ba9167d07b6402804719221fac6f387fe83d30b9c3bb8aac83cb079470e4175849e158c1f1836309f215cc28b84a702e90766713815681af119c6b3400981ae002418a40218012008206dc00901b5075e00484b0839300243b14095801202520e3c009079d06ce0048244832700243d44191801208fa0c6c0091c09060e0048538830300240c9414d801230b20a5c0090d65048e00481d681f3002417140078012001a06bc0090dcd0336004836c81130024370407380121b2a034c0090db5014e00486d2809f00242ab404d8012109a024c0090d9d011600481e880870024091404180121b2201fc0090d8500c600486be805300243334013801201a2007c3b508e1002600980430012003c01f804100621e5c014804f090a0ff402484431bd60132018c04308aa00c2009c0430012003c01f80410026002401f80410c2e010c0078487008a010401ac03516f1013e01f80410c2d00a602180090052003a025c6eb029209ca021c00f009e359c004814a8023149c5ee820c8013014c0218009002204a41cc40118022002402187030e89004608d80110586012c02980891a3231043528c0100e5022608d801106de1bda039c0110fae130437740538a52010a025c04b0022014608d836e80970a240048043085e24443dd82b3007e010425487d9073203e43444009808610bc00480318062003a004c04300121e5c21c811b00221e2c094804a809b0fa40084009801204a408d8011009a01445c6876e80a3004430886a10d3a192c2cf80510022149400783af09a60d941af875107961eac6a4851d0a6a1ba43608233055607ac60b40518022184434e8bf5001e0ebc6c18d730f4d01363d783610f0900260088073001e00fc020800900a2084c17287d31ad20132028c0730022064416782e5009b01140208b3914ca0ffc5a14009809e01340288053001101ce2308129001e11fc01f80410f29012e397836f0f2d01263c584390f2d010e021800f009e01346e58049007e010402184230e6901260218049007e010439a4049801e11dc22e404387d604cc5bd402988fe052a009c47f0dc5004601f8011001e004c021847b0052011402087870f3632ac0b18a7106521f72021c3eb0053004c007847f0f3601140208029006b19bc5b44031809a014c375845107b100a6009800f08fe121c5bc40138f7a004c3da80310fd210d4014804300621fa43de800f075e013402983df0fc60e4427b8cf30d2600d43258ce909662aa43ee4043806200d4009800f008611641c88ce8808712fc01ac7bd00261ed401887e9086a1f3c65a868b0d362ecc3c34031801e01340298504805300fc007804f0082359c39a4013801e013402983dd07ae1e1c01f8011012e3a14368400f809e013401a800f00621e1a007c035001e00a4021801300921dbc3b8843503d9012601a8043007e011402540138026023c01f80450026010c01a805300921e14025c45d0e81012622b850e808700d40e38013801e00a400980350ea61bfc0448ca716e207cc3b24013806a003c01480d7002613e428c804500861dc435e83bb15e22d7c02482330a6a19b45c28e030e15012628c8043007e089c3bc82bb180212ac6af4013802600d600780490052012c3b58045007e1e1c3a0820b07662d7c01a879a8097003c024804b00e61d3410583e901d21c22039c00f009200a4157804b809610bc22a84490fd21ebc2bd8784809700a406b803f00220114021804b194e1b343b284f900e608cc11387d70f0a0aec60083b30d422d7c32581d91c6d01ce28c8785183e19b45c28bb50e3d01262298049009600fc0088ca719821ebc3c2820b0c2205a41ed404b994e1fa2024c00f005215dc024878719820722024c04908a6014c289808f06cd0126660800f0052114c47c855b059e36bc14f82a700960674374403583e20ffc23e8b6c806306040f840298efe1e4438b80e90415004e25481f0801f0634107800f0f0e0b3435e8f190b1a306c161872a801f083c3c3820f031a14b40228013007e0104029801114ce2cfc59d833b001e28dc024837100e60c6459b400f805209540c68b3f008a2cec19d803f002202ac0218aed0082299c007820f0a5a013c026803500a2014c01380f50a122d2c2e4861313420cbc0b483c307822d340da81b3152211045f38003169235ac29d8423132a1e82014c18d167e011459d833b007e0044055804315da0104533800f041e14b401a8cb7146e009c07a8029078222fc31181b5036616d40018adb1b9a07d44d54029808a2cec0208a67067600fc00880ab169614b401480310c4a05a41e18a9108822f9c5a484230f4e187437440318082299c07a802700862bb401884bf1699012605583c10c4616d40b48dcd152204d44d540298026014c3e08adb00520c7459b402980862bb40d98029008a2cec01f80110082299c01a8303009232dc51b407386ea0de45a4814d1355012619d80ab01ea1a1402488bf0ab618545c0832a801f083c0c6852d009e01140218035001e004c01f804100a600443c285031bd2347c07187c1063a17841108a67167e2bb459d8a3715b62cdc055833b019a) (ReplayFast.packedGroup 6 0x2c405b854b096602b40438401127d02de24180db085e1044209838303663acc2bd82cf192a240a058c1930e7102b64b2897b1756249a053c4930e761242052c4b509c9021e1b582b5124e1484481407b9aea39cc2a54073818603e2037c57512e901ae162808680bb0b64210403d8aee0172015c0730041009e013802b014e2a92015c027007a297c01589eb014a05a406589a6805737445998075004e00ac4d38159016202bc23c8b2b00f62bea013c06f015a01ac4d18b83004e27ac01e8a5f02d2048a035c0ad08c62ccc1d7806f165a00ac5198e8107e20fcc1a8861916620e441eb859d018e2edc3988150804f02b4231806f165a009c19b834300f22caa013c0ad00de02dc5c180b900de2cb401e8a5f005628cc7498075003201ac4d38e810176009c0d880dd022a004a013c0271bc6370a05dc0b91aa602b205bc06f08c600ac03c83511d0102b60378b2d015a2c9c0158a33007a297c05b8aa502ba2a343a78165163e308400180d3017502de0378b2d005628cc1f88b31024602b4593806f165a00ac51983f116623a0401e8a5f166611e405d816901ba0c044f540ad805606ac037c0ad01a22a940538463007a297c0158a3301ea009c01c874f02ba05945468b1f166601bc61084751656000c59880d3017e0bec2d58b0f0c4a0fd408c8b2506a604342b58ad9166a074429780b706fa269a05fc0d1154a00f452f815d151a01bc05f8b2a81a706d40dd8ae50d5a2b62068c0d3015902fe19d8341164e086c59240ad815a2ebc01e8a5f154a1d3c0ae8c8b151902b60158a33015a2cc41fa8102815b045c0568b2b007a297c0158a3301ea00e40998147151a269c0b489eb188e0c040018b0f03820412056c357015a2a3401e8a5f02d20552056cd6900df00f46f0874e805700ac0378b2b018e043c6e58b3280df00ac01e8a5f01a22a3403780b902d227aa037c06f13d60344546803d02d2297a037c0ad01a22a341d7802b028a2ccc23e814107f6269c592839b0c5a01bc05883411b5a0ad42da802b08fa05044d38025021e00f452f803901ce169c0d88c470602004c001835b110502b60158145015a2cb41a189a701622cc41be80d1151a36ec01e8a5f0072009407d85b70b562a34015803d14be05a44f5803d14be2a3469180bf02d62c7a05fcef7044a02fc00140d388fa2cca068c12d0055032e0978a8c815b0504015c03d14be2a94065802b165a00f452f8aa501ee00e406a8139166204d44d380ad02ca1d3c58f8de118422cac001834306fa0bec587846b0daa2b62015caa5007a297c06580d3164a2ccc015847b16562a940538475007a297c07b8039026a269c068802504aa15a458780dd0aca09a459a8bbf068a2b942d485fb0501034e552803d14be03fc599802b08f62cac23a8b3106ea0d0455280a7007a297c07b8039134e055c0b2874f163e308400182fb161e39ac59a81c30d0500ae01e8a5f154a034c0158569161d00ae552815f16562cc40798113007a297c07b8039082a15940308353069a2cd45928b27038a00ac1ba820d0e9e322c0ab415f8226057a079c113154a03cc59884691656057e1ab841481ff04d406540f3954a00f452f80d38272032e0ae8a8c807b00f459940bf836a2b9201ec0cb1af62c3c0b08a8d01e611f47828d5d146603fc6e28b27007a30bc59580d3020a02fc4d340d3961e06dc0e081c5037a03745728afb166a2b640698b24820b0824081c68d164903ce06580f3020a269c05881031655041606581470282057a081c47f135903ce59680cb0206269c0a080cb028e03ca081c10502062c9a0d5c21b1d0104160b08a8d004a35ec5878b2d035604142db8d9a835735ec08380dd1d0105860658c71025a04cc0afcb2d01e728cc1f88b308197032c59380f30207086c0838e8081e7032c1988b2681972a940658c71151a35ec587815f02c235744f58b1f002a087417d80028197041c596833d154a00f40538d7b14662a94596810307e23a0459880dd01960dc41cb8683134d037658781bd0355032e5968a331d02009c5528103065e172406585911a6615b2065c0dd019603ca0d5c1ab15b1029e05680a7134e01d44f541cf806e12320d5cb0f036e07040e28ae515f606ac59a415580f227aa086c353039e04340aa41cf839e11ec59583450ad62cd20e7c119082905560e78a5e821b0d4c0868c71082a30d423a810702a9073e0c58353186a2a940e7811302ba2a3406a856904d2038a0e7c353186a2a940e785691466062c58785911a8a1bca0e7c0b5015a029c59589a713d60e4c3db41a98a5608542a2412382662a32069c123039e034c06a81a90432085c0b6412382460c2c740420d816a0cec1df8075074a27aa105c101004e0d0c77c41f3830637620f8c443130107b621b844312c900c60e780308357350c00e81aa83d31aac50e40bb81ea009c01c833d1de501ee03d83d518c20e5405d41258b823732060c24303c63a6a045c125011501565d1892e8097201c3bb82e70ff2342406080550ffa05ec2ca86a30b4207b402581e883db1ff440183b50a52304202ac80708a21fdc0f6880317ca0ecc27c8b4b0d422cfc32584771c6e111402a87fe83db11443fb88070dd6111c64a87fa8183201c3fc82e70eee20142ca869d0b3e07b4060838318fe1fda060c7f90b2a1a742cf8bf50d42))) (q (q (ReplayFast.packedGroup 6 0x220400c805111320f946528be880a30afc02888ae810713dc02888990c7a222a028c08310e60b6402888a10ab6222c29282a30d3236bc27f88ad1cde2202041c0511caa2282028c05110e6222c0418899086a2ff43ce8bfb11020a7c45681e70056399c14b40839116014443984630252156c04184db1101014602888810ab6030a028c4630b16226402884da8187020c44540a981523bfa05dcbcf017a306c04f40b7825a2f0c0e8826a807300e4024c2851c2100e601c8283016e13242b640398092071c13980b71ace00e45cc40b7816e15a413540b7822602dc058814a816f15a41348bbf0aca385c625829b1cce0ba46f0822a816307541c340ad946e097456d40ab9ca6118204dc0010ad9025629687e680f701d4113403783ce00dc14d405f822a0a6201bc12f006300dc01840418906036a01bc569004e0104001403183ce0a6c0188133025a2dec5bc83f1148900c60f38b5b03fe00dc14d80311d320814288848b025209d463540378c4200dc01881e7191e122201bc1e7040a14445ad81ff053604a4096813302e21e7c2dd8e888063017c2b681e70062031c27e81150536004c1a8812d116d00c60f38e99040a00c424683d48063079c14d8e99040a144401b803080bf079c74c820507aa07fc0f38e99040a073c1ac81d303e5010617a8b1a807300c404a40359e0e041c0ad403182521162017c1111c6900a653e8ac90e6a05946108b488047120c06d844908a6101c0118959125e017c3218635184e22e2011c02308a600a433b82b48047120c06d80228053146424180db08a610bc20383e1083e2f8c34e8bf517d22212011c2c7059e22e200ec0370925005600e8e8880030004011811502fe001c00a80190706196c14c854b005a121423f8e7316ae28fc1f98b748003008c08a817f000e0a0c69280490a96139c0148449006210ac69181cd05d204bc0004029804604540bf8007050601242748d2508c21224099866105ca233469187da8003006401c8023022a07540248029066e00540568ef504aa385c3bb8a3513e62cf45a38aeb168226a408080ab03720002011c567014e0f4c1e88015005e07540118223006a006439a4035814e088c6f081f8805f029c1118015006a37846bd80191d6a00bc1c186b51486026c5608a9b158e070c1f98ab100f6010428087bf035234b204dc01916ee00641c18a9507e6026c0ae8a7a81371c140e180b300822d6201ac015005e35ec111801916fa088c00c8035038606fc0dc8ad1177e2b7201ac01904461ad41c18463006a1d9c020809a807300e4388409b84463a22020c52d060a01ec39684990cf612f201ac6b515821bc454d89d9068e02a431d8293060a1bea00ac019022200d405383d307a20724111810701c638d400a83f90336027201ac111028a066c0038143028201042a584e90cb6099401a40418222317402440358a0e081a018c54b03aa13a4273852b048e01040c18ef508561adc0938131025a1b6470440198062006405b85650a9500c600c84130822064a00ec3f11475006600c8383085e00c42448e7307a20f4c246801d0a5605f400381b30ada312c0e486b904563a4c00a80e3116d00c600e842f006a118404d8ef50cbe13240c180310925026e0cd852b0506394c14282e50092001c04d80a709d237440968131046100d62b684c70992060c00e842f09261184018c2eb1caa0b9200ec01d07a20f4c01a81c9085e00c42468019070639cc6bd8c6108c20ba405880bb05be1fd205dc0bb07da0342058c42f0dd6110c174816701a602c475980bb07da0f9c4318311130e22bc2b882a9176902ee53089ed02c62a9a058c8b912b225144be882101d2025c4e240358ada00741c180c9081a00c600e83d1006a00c42b64035803a11fc1e8842f0dd60e0c0c080291d6a0ccc21280c3056a35ec01a401d814e00742b684c7006313240c1401d885e029c08a801d00620c8a04dc56711ed007621780a7022a0074018c19b000d0076217848907061bac05384611cce1454275827b039a05dc00c854b0466395c215811b006204b400e4031888600c404d88211ada204204dc09b03e20b4447f409b82e635b45b188c8806322e444781730fe500763bb80bb0ab60074018887b110e05cc3f840318062068c49189290c6e1532018c80d00b6012a00eca2b07e22ba200cc4bf005a02c42b68019014e0454670829880330f4c065852b070631e41e883190032026c21784eb00621184733842b003a034e0948776817702ec15a40cb805a31e46da8995071607ba00ec4bf016215b46bd802d18f210bc1c18319003a11ac065811503d20fc4068c9f114c5032e01684bf0ada07440cd8012816300c4209841108f602c205fc1fd13ed02ee481892f110a202c16d892680630e0c63c802d097e10bc05d8313017e00c405b848e818710dc22181ed129225ac409893505b62272018c02d090e00c439c40bf891a15b40e88182817738cc18c8351091102de2b4847b082610440c98d6915cd02b6295865f1012001a043c5530906036c217840707061124043896b125e25641f18be90c8618d44a28bd31301021e224848301b610bc04389490af624c2043c48301b6120421784110826101c1c183e10162021c48c893512c214942af831107ee18ac5c2858e810f0e0c2038413082210bc241848101b6) (ReplayFast.packedGroup 6 0x2d140a08a37028e0fc45a4407d834a2c42039c3bb076a04e2034ca9702d629fa01fcb4b141e05bc53f403783f605fc01f806903f600dc23e827703f6045c0348073082205fc0c186b900f613f2034c2e5006f01cc0fd847d00d200da039c2ad03f611f407187d080d3031401fc1d5007d014e009819a809f021415080b2807b006458c800305f62b240be817f000e3792015c013004d007e0568026802700ac009801f007a052c1068772803f007c020ce1700fa3312018c24b18b5004e14f801f005601240188463054e333c020817f026604b409780b7007e004c521803516ee0cdc53e80fb0a12172c1f9860916b2103c10d8640808300ac14f803d009200c406d8ac900820be4001846101e5010614f828301621c9c17b8af6805700f400f82a7004201043af802a8083007c010803d054e2e3415b8c7f0d162e14308884a8063007c0188021006200f415384431e2900c600c801f0082013c0048031053e007c1358283007a002465c8121009203c400c84390056033c221832507c221fc28c87d48063007c14f8cb919320aec2bc803d026a02340188439046600ac2218325122a0294489404f807a1182023c4c306261292020ccc5003d00f672b801f807a0a8c00f80e30082011c00283b901660114479864d11a1011e023855b087e19fc02788dd1bce236427d8cea809f0ef446d40478cfe235a020c069007a0a8c14f8283050a0104039842f008e0114289808f009e032c02983671c7e3ab462c80df04da303c5df85e280e7038c05a80a28083006400080730a9a04ac2b58041035e1eb2034c0e300d202d639d87d080d301a405a40cd808a144c047800b03b102d607182a3053e000c17a8b1116320b9c73a804680d30a8c01e80e300d2011c051c2e5169101a614f8d650162032a023c4430165007e071803d0546007c034804711a901a62ad801f054601a473780a280d3156c00f803d05460a7c03480a3816613fc2218c050a9901a6283808f089a0794026c45f0099007e01e801f1af601a200fc2e5007a0a8c03482a7053e299c2b48b4501f60784132856715b633845a6854d0ab60d1c05181ad0ec2007c676831f01662cdc24d88ef1d5623ca051c567169a099456d80df03122bb406685d9095603ac0518b3b155a072405a834b167d07865a28a3703c2159c5a6854d177e2bb42558b3b043623020f0c29f04d901a614f8d6500d20b9458882f7155a03ac135403d81160a8c1538b8d007906ee094814a82bf13e4187406f892a01ba074c0e90b05043e50d814514f9033e217844301960ad201ec03d1061011e14f80cf0eee0b9c0238878819f0b9414e40b390de22ec2a688c718661a8461f869f021e0ad4194827117b1011e2028ec8800b001442d815f00562384151807e8057001442d8e5f008e14ac059802b123502ce002885b0556011c01c815f1a3a24142a34047800a216c6908969011a01f4023891a80fb00ac10f8c18808f258c0af88f5126d0016002815f054e00b61568026800b057c4708251008e13542ae82a7000a194444689691a921a442fa889f04fa38f45d2400591c20b04002827d113d00160af82a70aba011c26a857d0d2217b4349861b11c210ec3068251111a14b40ee881503be07843d887b305fa0bfc12f8261016606ec0c580cf047a030401685e700fa023c4b180051236110c186404791c2057c02389691a921a2c5d68230808f011c118c2c10519011e0af82a70aba310434b857f0032011c4af40e781ce0632110c2211242110c0df422b85ca2004174422785563612042cba30109008e5d18022844b2e8c633408b9746022a019cba3006508865d182e0843b2e8c748421997461dea10bcba30eb908565d18b9684272e8c66f420f9746386a106cba30b7508265d1896c840f2e8c4be420597461c720fecba30e3107e65d1887683e72e8c44e41f1974622520f7cba3102507b65d187ee83d32e8c42741d3974625720e8cba311a5073e5d1883a839b2e8c4b241c79746229a0e2cba310bd07065d18970837f2e8c4bc41bd9746223a0dccba3117106de5d188e8836b2e8c4a741b19746247a0d5cba3127506a65d1881a83372e8c4a041979746203a0c9cba3104106365d1895883032e8c47f4173974626020b8cba312a905a65d188b482cf2e8c4a14165974625120b1cba3130505865d1893482bf2e8c4b5415d974625fa0accba31051055e5d1886c82ab2e8c4294151974621620a5cba308b104e65d18902824f2e8c40541239746246208ccba31109044e5d18846821f2e8c462410d9746249a082cba312c1040e5d1881e81ff2e8c49f40fd9746249207ccba312a503de5d188f081eb02bc63a40739bda197c03988cc81df03bc64b82f281e712340a5848e81d70514096842a81cf2e8c07488b881a70f8c06940e3858e0b3c0cb40dd859e0b1c454406f87c2157c03740d382f6034a06ac25105b20a3a069c4330c7e322200ac0151d121e345aa40d182f209fc17f407f8566009a01ac03500fd032e7188513011e014c0f2818c818f38ac07e40c38686378a041c0eb1a963b02028c89100a205ec0288083115e102461d846f11320a8c72b88728107020c45688ab092e1bac28180511bd2113c22b8ca1104e226444088730ac609442d740519142020c45680511161020e4588ba3010622ba028c8910706)) (q (ReplayFast.packedGroup 6 0x13c2fb8038809f00940b2818d0c3e01641948172808f11ec01b4039830206e416980e71a1e055c159840514cd00c61af836302c100960128055006200b40594031856a00942ad83e109a2221a017c0b5055a032c6a381e7006204d404f8bbf0281009601782ad00560092017c0470166009403282a5005e0b5441f85950d3a167c4228025009e34da017c0470166009403282a500ce210c01780391dd9019e02380b3004a019416a816709ad019602380b310461304012404780fe009201cc0a10d39009601282b3008d0096012804700ca00e40f3812b19e10196012804702320b2405980fb01fa2e4c032869e808f046408980670362011c059817b0109011e089811900ce06c472b87990245009603381b1023205ec012829f09420acc0894025808e046416480270466009417280670362395c035404780ce009c08c81b11c061a942d180031ce209ec0408d65008e02cc2d28b9904d603b4106814b025a00a2039cdc900c22cfa035c15b0245019e08c82b5059201cc5f1869f0bea344c089813900d6048c729802f0166011c129873d00cd01ae0ca836500d602ca039c525027101ae34f869d0bea2fd46898d831afa044a033c69d172a1a84325869f02320b241598ccf0166094c023806f177234f407e81db1a05011e14f82890026013c033811900e614340ce8e25008e043403581271d4a0644070828504cd01ce08c8e030d42192c32b82c30512084c07e84e51c1e127c11981270316078c0ff820105ca01d46c5406780260464701869f0512013c2598ce101fa019603782b480c301cc087403f822a10b2017c449005e395407782e70eee00645a4402f8aca00542248493018a1124000803c802b0054094801708fe11f423c8015025e04b47838dd105ca063c00d8065005e29dc0b78a04805f0df44c883f11365006e0178a36802b005c23e8479007e006c00a803f002e11e4184801b08fa11fc08381431bde0b94033403f802e11e423e803f00c202fc6f7815c80c300fc00b847908fa394c030406782da01d431682b500ca00da030cf0d01c62cdc5a283ed169100fe0338061002e11f41aa856d1af62fbc0c28b5d1e1a05b200dc30717dd005e04e80890036332c05e8def013a022400b8e9305ca00fa05ec09d0112005c749801b0262332c3b4409d8112005c224816b013a02f4247416b87521124044801b1aba12320b4c2cf058e06e20b3c0b304a217ba05fc143002901a60348b4a817705f4003809a813f02fc04f80bb0255058e22f816309761f220b1c45f0fa5057601980268143167c050415b83ce32c420c829a80f708a403d8cfa8103046413e8112801b14b4006403d807a02020a6c22b010100c60188080803300640404039807202020a0c60b010100060008080803b14b400e409b8136020205dc0bb0101021e0438080818303040404135853a0202095c8cd010104860eb8080822f3a64040411589ce0202088c5490101043e296821c821706cc04040fb9bce0202079c52d1b1d001e003808081df197c04040df9a3a020206dc3830101033e296820e819737d404040c58a820202061c52b010102fe28380808173131c04040b78a5a0f7205ac243010102c61e98080815f0f24040407d80fa161a007c4f7086a003a020c041004102161508084815b004c11740a98cf20892052c01316a1028e094822680930aac0244099886e05d2008c2cd00210216164819e810302040098085193e009a042c081010a10fc009817b0132009c55681491691026616383c6810b0f1c05180850102156c5c68d050d3a016c46e859f0131028e05283c7010a02042ad805b0102004c16e8df3107213fc27d88c3008a23ba042c9570102028c4b4855b002616044968e5911fa002404240a38146029672a80848147028c040807f802601fa051c8fd10d602044ab83e10ab60f1c1608d13052217ca04cc0810026021467e80090649021604c8081010a247463f868b170a25dc68288a4810b02140408cbf12b6004c67e868b0d36084449c402d802600b204cc8e7129a020451088a4810b25dc040843912b6110c48e8369085e132c47387c70026009c159831710b90036289800d05e20e8200fc01f004d02060b481630a860f1c0b881670c6a180c0ae407d9a4603ba02fc023044500de6498b3a803f00dc14f805f003e009413681f70d0d00de01b8aad05ee102c588405f806e2ab417b8b11003e009406f805f00c2322c43a868880bf04440ea85e9081500de012812d146e04cc5a480c507e202045a5402f87e22d1200fc02f025a007a017caad05ee2c44017801f946e0a7c03e801f04b22c4402f8037053e01f400982a1155a021470c817b036d021614f8025006e01f400f81f502b600cc0a5829f004a01f400f81f5010a056a03ec03700f9021639d8b4a80fb004c0e7803302a2055c10b8d071c9500de14f8cb0804b02144d5807d053e0bb4556802502fe2d2c2318003015e00dc5a281150e7611fc5a48b3f06fa1e241a185bd0c520f141f783ed029a2cda012c003010a26ac057802500fa0a7c1768aad006e2d1408a8bc10fbe02e459f810b13ee02a42db85b30b7a16d42df8629013202fc051820b018628dc6d98a668147070c1a78b4c81330d0c0858003015e009404c8237046a0f0410580c31af60df4087408580fa0a7c1768aad006e) (q (ReplayFast.packedGroup 6 0x1a7c03780df0411003e00d8017001e003400e8e570a9900764b985270026077430388a28037206400bc00d002e006c72b804a8037005c007881d059e029440b851f00061b7c07d87ec802f003c009800d08be0b2c00b801b01460b9c1598b1c8037117c007800d1cae0b9c03e88cb0982213200bc2cb08be00344a8893d012e0ca400b8e5705cd005e59c833513e9005607d88e2801f003400780119cae06da007c1bf03520b340e381c10346094c29381dd1802181c350869f0bca17d4008400d801200340df802d12bd0036006855b171a235c02d8896801b074c0db811f059e0f8c22d81aa801705fc05d4009800600bc66240058172104404d40038006001400982cf1b5e156c002c003000a002400582e5006600540128cc10bbe0d4400d8369089a023c0078793012a03cc006828700ad003e612869f0bea0b3c00b8ea9001e086c23d803702a9006e1b4844d184a1a745ca82cf02b207e406a811b08520c2426d8ea9008e07c200ac009000a002c019800305ca309435285a30d3a2e5434f85f50d42192c30f82cf09f200540ac81fd040a07c40de81f901a2307c02c8d4101aa08e419381df023a024a00ac00f02aa07a40e7813d183e04ec13c81ed0466263a007cd13099a0742005c0090006309434f85f50d42187c00282cf055a010472a812919860094217803b038a071c68780e500c237240d586e5012204ea004c003184a1a745ca869f0bea0014004800b001e00540ac8195039d00566898e4903f1003e0aa8e4903a1002e0018005184a1a7c2fa8009008215540124009859e07cc10a8d0f02a1001600a800500060024172800f004a002c27a8495184a1a8415982cf0a3215c40188655004e007c1458a90802b000c00482e5001e0acc167801b0892005400f80c68037000c16780728013003c0128009001612d400182cf1cae006a002c00f0012002c25a8003184a1a745fa82b3059e0074013807305ca3c3472b811b0009007600780250012002c25a84b319c2000c16782191caa006e33b81cc801f00242598ce1008208640078003184a1a745fa801b1c9606f200dc00f0006309434e825300b9003e0078009001612d40e6400f8006010417282cf0035002e00484b319c2000c612869d059e0144005802500820b9407b825300ba006c082400b800600242598ce100a2309434f85f50d42192c15982cf0cee041472b82e501ee002c081800f046601ec0d0827901f1003e60f80fe801708dc0ee875701fd00260018c250d42192c1598009046608dc005800f008a3a9401284cf032d003e15981031cea009426780fe8017000c61286a10cae192c004800b046e08cc34e8b95056613d475d83af001e00946608041182e39d40ed804b03de047c3f0400f80063914612400b84660acc0678e751d4a00943dc80508013000c28c85330a6e135427c84f5075e00940228cc1008203dc0288105023e19aa002c0531c2a0732001c00300fe002a001c02b0042003c1d7800b0566000c229800919820332001c00b001e0ebc0158021003a000c01c8e53199e00140548c71004600a2001c2b3004e000c31082f90ad62b32015c021001600ac0128039002a0014667808d02362f0c30782068057008400481b902d20b94074818c804306fc00783b502c9003e00781bf0016008401280390b4a034c0024021801e06fc00580211cfa32e4002811b0862193c6084021801e06fc0bd816905ca2cfc6a88aac801f003c012800b02d2039c0108ea91a4a334c1d1402194ce29fc05582e4801f0634005837109f200e472980050152189c32286490c96175428e819303d6012433081b901e2039c08d89b114fa05dc02f400b801e0084005883d1a921a442fa88d51a2621e2005c00f09ee002c010808b058200ac37e86f90ab63bac72c8693000a186c30f864b0892214442a83e1006a0dc41d9835f088604ec60f801515920e140af806d047205e407a403590a2146c42a8eeb0d2e168c34886350d26192c37e84f7004a33042ef808f075e086c43380ad0a620ca425c84b70476100c39f402b8582003c27b802101161574128888d0236047c00280210116002c0078035004a112400a802b008601d4221877c8087002c00a844902a616b44d78631085500ae6a486910bda15740c5826301b2072c015403588922e82007c02102ae0604007811b1c8e18040c082510aea063403b8172801f002c010803908a606040ab81651c9a2e84002400b8042022c013800b02ae060401c81bf0582094400784db0f4a0012007c17b027e04dc0988a2315920fd41f8843115662b0c0028353175e02dc660400b8042022c01380e305ca002c1108b49027e05240a78a91155a12b44d5817b02f236746e48cd311d622a42db8b3f168a0af42a8400b801e008407184f706e211342ad800b10c223ac5d38892801f0084002800f005b3964475400b8042022c2ad8eeb0d2a1684349864b004a023c28984f7004e05ec0078cc10bbe11341d7802d00160d245d08dc7026e04c428e86bb13ba288c0c38997157211cc08081251b9a020c2db400f82f60084045800500e2003c468402d811e144c660844d00860ebc2768515015a08cc10181990099008601680211cae055c0dc8025000a02640b9401b811e11345a48cc10a260da41598045006a002c6e3868901d635a400d403985ca) (ReplayFast.packedGroup 4 0xd0006000400c8005000e00242b48087007a042c00740078006003404d800b0162001a005c00d0006002c0534001801a104c001800d02fa036c053800101360044064873b15cd0046006800301b6029c000809b019200f2006c45f0019003e3bb82e716910036008800f026600343b4800f002205240a28133028e00340348ef7060214fa006c011001a004c640800300c605243c081470212048408b401380260044001801502661e04088842d02950056008814b002600340d380030aca31c401f40138022000c00980150266035c034838d029900560098003002a02bc03c83a8802b00440a58013002a185c0b181bb05c900566f08bcf0859004e4d680131af615b46c88ae6802735a40074011801a2dec21f800902d21f42007cc81001b003400a8011001e22a441284c11cae21c2007c01100260054001800d001e030c00b886112a2157468985f30bd634e40c58e57016a078c06082e500ea08b200bc011002a0b7400b85991065005e72b800c802b0374001800d001e39b400a81bf036a071c0db801717250056006800f1cda156c00d801511d639e44a840158026000c006800f1cda016c6f984fb0029006e009800d001e39b443888a90b260dbc34e811b0b3e32ec41b8024802300340088003001e0a241728134802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19517 : (runProg 6 (evenMask 217) (s19517,get4 s19517 0) p19517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h86 h96 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19517 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5230 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1124 86),Z7023,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R (R Z2210 u47 47) u59 59),Z3593⟩,⟨⟨(R Z250 u14 14),(R Z5448 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1418 u60 60),Z7298,(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2491,Z3841⟩,⟨⟨(R u4 Z561 4),(R (R Z5654 u103 103) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z7672 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u117 Z2780 117),(R Z4314 u91 91)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5868 u115 115) u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z1945,Z3183,(R Z4545 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5312 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1165,Z7078,Z1165,Z1165⟩,(R Z2321 u47 47),Z3686⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5488 u91 91),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u32 Z1501 32),(R (R Z7443 u64 64) u128 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2585,Z3884⟩,⟨⟨(R u78 Z631 78),(R Z5692 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1764 u106 106),Z7744,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2818 53),(R (R Z4365 u91 91) u127 127)⟩,⟨⟨Z917,Z6831,Z917,Z917⟩,Z1975,Z3337,Z4626⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5354 u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1211 86),Z7168,(R u86 Z1211 86),(R u86 Z1211 86)⟩,Z2362,Z3735⟩,⟨⟨(R u68 Z372 68),(R Z5527 u115 115),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z7479,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,Z2704,Z4224⟩,⟨⟨(R u78 Z689 78),(R (R Z5745 u103 103) u115 115),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1831 4),Z7787,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2904,Z4408⟩,⟨⟨(R u4 Z987 4),Z6902,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2053,Z3384,(R Z4674 u115 115)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5402 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1311,Z7257,Z1311,Z1311⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3791⟩,⟨⟨(R u78 Z478 78),(R Z5565 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7579,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R u53 Z2735 53),(R Z4272 u103 103)⟩,⟨⟨(R u15 Z708 15),Z5826,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u53 Z1877 53),Z7823,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u57 Z2955 57),Z4500⟩,⟨⟨(R u53 Z1043 53),(R (R Z6970 u64 64) u128 128),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u57 (R u42 Z2086 42) 57),Z3498,(R Z4718 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5249 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1128 86),(R (R Z7030 u64 64) u128 128),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u42 Z2243 42),Z3613⟩,⟨⟨(R u78 Z263 78),(R (R Z5456 u91 91) u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1447,Z7339,Z1447,Z1447⟩,(R Z2501 u128 128),Z3868⟩,⟨⟨(R u68 Z577 68),(R Z5673 u107 107),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1698 65),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2784 117),(R Z4324 u91 91)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z6597 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1950,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4589 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5325 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,Z7087,Z1177,Z1177⟩,(R Z2345 u125 125),Z3696⟩,⟨⟨(R u4 Z340 4),(R (R Z5493 u91 91) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1531 86),Z7456,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R (R Z2611 u113 113) u122 122),Z3918⟩,⟨⟨(R u78 Z635 78),(R (R Z5701 u115 115) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1782,(R Z7756 u47 47),Z1782,Z1782⟩,(R u53 Z2822 53),Z4376⟩,⟨⟨(R Z964 u91 91),Z6852,(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z1998 u47 47),Z3352,Z4634⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5362 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1221 86),Z7179,(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R u78 Z2378 78),Z3741⟩,⟨⟨(R u68 Z379 68),(R (R Z5533 u103 103) u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1560 32),(R (R Z7485 u64 64) u128 128),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u124 Z2710 124),Z4238⟩,⟨⟨(R u78 Z694 78),(R Z5794 u107 107),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u68 Z1848 68),(R (R Z7793 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2909 u128 128),(R Z4418 u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z6914 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2068,Z3417,Z4686⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5413,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z7266,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2469,Z3806⟩,⟨⟨(R u15 Z512 15),Z5570,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z7600,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩,(R u117 Z2741 117),Z4284⟩,⟨⟨(R u15 Z716 15),(R Z5834 u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 Z1905 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u124 (R u123 Z3088 123) 124),(R Z4510 u127 127)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z6998 u47 47),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R u42 Z2143 42),Z3563,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5283 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R (R Z7036 u64 64) u128 128),Z1154,Z1154⟩,(R u124 Z2285 124),Z3619⟩,⟨⟨Z281,(R (R Z5475 u91 91) u107 107),Z281,Z281⟩,⟨Z1471,(R (R Z7369 u64 64) u128 128),Z1471,Z1471⟩,(R Z2505 u128 128),Z3876⟩,⟨⟨(R u68 Z586 68),Z5680,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u42 Z1729 42),(R (R Z7704 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 (R u86 Z2788 86) 117),(R (R Z4349 u91 91) u115 115)⟩,⟨⟨Z888,(R (R Z6747 u64 64) u128 128),Z888,Z888⟩,Z1961,(R (R Z3233 u59 59) u64 64),(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5332,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1181,Z7126,Z1181,Z1181⟩,(R u42 Z2349 42),Z3713⟩,⟨⟨(R u4 Z347 4),(R (R Z5498 u91 91) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u78 Z1536 78),Z7464,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2639 u59 59),(R Z3970 u127 127)⟩,⟨⟨(R u78 Z681 78),(R (R Z5723 u103 103) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z7765 u64 64) u128 128),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R Z2880 u64 64),Z4389⟩,⟨⟨Z970,(R (R Z6873 u64 64) u128 128),Z970,Z970⟩,Z2032,Z3359,(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5372 u103 103) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z7193,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2388,Z3762⟩,⟨⟨(R u1 Z398 1),(R (R Z5541 u103 103) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1564,Z7508,Z1564,Z1564⟩,(R u53 Z2723 53),(R Z4252 u127 127)⟩,⟨⟨(R u78 Z699 78),(R (R Z5801 u107 107) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1857 68),(R (R Z7802 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2918 57),Z4484⟩,⟨⟨(R u68 Z1010 68),Z6928,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2073,Z3427,(R Z4693 u115 115)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5424 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1355,(R (R Z7277 u64 64) u128 128),Z1355,Z1355⟩,(R (R Z2478 u47 47) u64 64),Z3828⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z5575,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R u32 Z1612 32),(R (R Z7622 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4297⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5845 u115 115),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1924,(R (R Z7839 u64 64) u128 128),Z1924,Z1924⟩,(R u57 (R u53 Z3116 53) 57),(R Z4528 u103 103)⟩,⟨⟨(R u86 Z1105 86),Z7004,(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R u42 Z2149 42),Z3570,(R Z5210 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5293 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R Z7050 u47 47),Z1161,Z1161⟩,(R Z2316 u47 47),Z3674⟩,⟨⟨Z304,(R Z5482 u91 91),Z304,Z304⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7422 u64 64) u128 128),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2560,Z3880⟩,⟨⟨(R u68 Z592 68),Z5685,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),(R (R Z7729 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2808 53),(R Z4361 u91 91)⟩,⟨⟨(R u86 Z897 86),Z6796,(R u86 Z897 86),(R u86 Z897 86)⟩,Z1971,Z3317,(R (R Z4617 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5336,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1200 32),Z7148,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u42 Z2354 42),Z3727⟩,⟨⟨(R u68 Z365 68),(R (R Z5508 u91 91) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z7473 u64 64) u128 128),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,Z2673,Z4206⟩,⟨⟨(R u78 Z685 78),(R Z5734 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1822 4),(R Z7779 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2885 u64 64),(R Z4402 u115 115)⟩,⟨⟨(R u4 Z980 4),Z6884,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2042,Z3376,Z4666⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5395,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1300,(R (R Z7201 u64 64) u128 128),Z1300,Z1300⟩,(R Z2395 u106 106),Z3782⟩,⟨⟨Z440,Z5560,Z440,Z440⟩,⟨(R u15 Z1569 15),(R (R Z7530 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2728 53),Z4265⟩,⟨⟨(R u78 Z703 78),(R (R Z5816 u107 107) u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u68 Z1863 68),(R (R Z7814 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2951 57),(R Z4494 u115 115)⟩,⟨⟨(R u68 Z1016 68),Z6942,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2079 u103 103),Z3489,(R (R Z4705 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5430 u91 91) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1367 u59 59),(R Z7284 u47 47),(R Z1367 u59 59),(R Z1367 u59 59)⟩,Z2484,Z3833⟩,⟨⟨(R u4 Z554 4),(R (R Z5580 u115 115) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1620 32),(R (R Z7642 u64 64) u128 128),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2756 53),(R Z4309 u127 127)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5852 u127 127),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1937,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1937,Z1937⟩,Z3178,(R (R Z4536 u103 103) u115 115)⟩,⟨⟨(R u86 Z1116 86),Z7012,(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u42 Z2158 42),Z3585,(R Z5224 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5231,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1125 86),(R Z7024 u47 47),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R (R Z2212 u47 47) u59 59),Z3594⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z5450 u91 91),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u124 Z1435 124),Z7303,(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2493,Z3854⟩,⟨⟨(R u4 Z564 4),(R Z5661 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),(R (R Z7677 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2781 117),(R Z4316 u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5871 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1946,(R Z3184 u64 64),(R Z4546 u103 103)⟩⟩,⟨⟨⟨Z35,(R Z5315 u91 91),Z35,Z35⟩,⟨Z1169,(R (R Z7081 u64 64) u128 128),Z1169,Z1169⟩,Z2325,Z3690⟩,⟨⟨Z334,(R (R Z5489 u91 91) u115 115),Z334,Z334⟩,⟨(R u32 Z1504 32),Z7449,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2602,Z3885⟩,⟨⟨(R u78 Z632 78),(R Z5693 u115 115),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,(R Z7745 u47 47),Z1765,Z1765⟩,(R u53 Z2819 53),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z935,Z6844,Z935,Z935⟩,Z1976,Z3339,Z4628⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5355,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1212 86),(R (R Z7169 u64 64) u128 128),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u42 Z2365 42),Z3737⟩,⟨⟨(R u68 Z373 68),Z5528,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1557 32),(R (R Z7482 u64 64) u128 128),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u124 Z2706 124),Z4230⟩,⟨⟨(R u78 Z690 78),(R Z5748 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1836 4),(R Z7788 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2906 u128 128),Z4414⟩,⟨⟨(R u4 Z989 4),Z6908,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2055,Z3412,(R Z4676 u115 115)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5406,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1313,Z7260,Z1313,Z1313⟩,Z2454,Z3799⟩,⟨⟨(R Z490 u106 106),Z5566,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z7587 u64 64) u128 128),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,(R u53 Z2736 53),(R Z4277 u107 107)⟩,⟨⟨(R u15 Z710 15),(R Z5827 u127 127),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 Z1879 53),(R Z7824 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 (R u42 Z2956 42) 57),Z4506⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z6978,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R u57 (R u42 Z2089 42) 57),Z3539,(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5256,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z7031 u47 47),Z1129,Z1129⟩,(R u42 Z2244 42),Z3614⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z5458 u91 91) u103 103),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1455,(R (R Z7342 u64 64) u128 128),Z1455,Z1455⟩,Z2502,Z3873⟩,⟨⟨(R u68 Z580 68),(R Z5676 u107 107),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,(R (R Z7687 u64 64) u128 128),Z1712,Z1712⟩,(R u117 Z2785 117),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨Z864,Z6722,Z864,Z864⟩,Z1951,(R (R Z3208 u125 125) u128 128),(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5328,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,Z7098,Z1178,Z1178⟩,(R (R Z2346 u105 105) u125 125),Z3707⟩,⟨⟨(R u4 Z341 4),(R (R Z5494 u91 91) u115 115),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u78 Z1532 78),(R Z7458 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2623,Z3942⟩,⟨⟨(R Z651 u79 79),Z5703,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1788,(R (R Z7758 u64 64) u128 128),Z1788,Z1788⟩,(R u117 Z2836 117),(R Z4380 u103 103)⟩,⟨⟨(R Z966 u115 115),(R (R Z6855 u64 64) u128 128),(R Z966 u115 115),(R Z966 u115 115)⟩,(R Z2001 u47 47),Z3353,Z4636⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5365 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1224 86),Z7184,(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2382,Z3756⟩,⟨⟨Z387,(R Z5535 u103 103),Z387,Z387⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R Z2715 u115 115),Z4246⟩,⟨⟨(R u78 Z695 78),(R (R Z5795 u107 107) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1851 68),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2910 u128 128),(R Z4469 u103 103)⟩,⟨⟨(R u68 Z1004 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2070,Z3420,Z4688⟩⟩,⟨⟨⟨Z175,(R Z5414 u127 127),Z175,Z175⟩,⟨(R (R Z1337 u89 89) u122 122),Z7268,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z2472,Z3823⟩,⟨⟨Z517,(R Z5571 u127 127),Z517,Z517⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z7601,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,(R u117 Z2744 117),Z4290⟩,⟨⟨(R u15 Z717 15),(R Z5837 u127 127),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 Z1907 117),(R Z7834 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u124 Z3098 124),(R Z4512 u127 127)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7000 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u42 Z2145 42),Z3564,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5290,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1157,Z7038,Z1157,Z1157⟩,(R u124 Z2287 124),Z3620⟩,⟨⟨(R u15 Z290 15),(R (R Z5477 u91 91) u107 107),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1473,(R (R Z7387 u64 64) u128 128),Z1473,Z1473⟩,(R Z2506 u128 128),Z3877⟩,⟨⟨(R u68 Z587 68),Z5681,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1741,Z7708,Z1741,Z1741⟩,(R u117 (R u86 Z2789 86) 117),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨(R Z889 u22 22),(R (R Z6763 u64 64) u128 128),(R Z889 u22 22),(R Z889 u22 22)⟩,Z1963,(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5333,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R (R Z7136 u64 64) u128 128),Z1182,Z1182⟩,Z2350,Z3715⟩,⟨⟨(R u4 Z351 4),(R (R Z5499 u91 91) u115 115),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z7467 u64 64) u128 128),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,Z2666,Z4190⟩,⟨⟨(R u78 Z682 78),(R Z5728 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z1816 u103 103) u107 107) u115 115)⟩,(R Z2881 u64 64),Z4392⟩,⟨⟨(R u4 Z973 4),(R (R Z6877 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2033,Z3372,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5388 u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),Z7197,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u78 Z2389 78),Z3763⟩,⟨⟨(R u65 Z415 65),(R Z5557 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1565 15),(R (R Z7511 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u53 Z2724 53),(R Z4254 u91 91)⟩,⟨⟨(R u78 Z700 78),(R Z5805 u107 107),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1859 68),(R (R Z7807 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2927 57),Z4488⟩,⟨⟨(R u68 Z1012 68),(R (R Z6931 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2076,Z3465,(R Z4701 u115 115)⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z5425 u91 91),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1363 u59 59),Z7279,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R (R Z2479 u47 47) u64 64),Z3829⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z5576 u127 127),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R u32 Z1614 32),(R (R Z7629 u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2753,Z4298⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5846 u115 115) u127 127),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1925,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1925,Z1925⟩,(R u57 (R u53 Z3122 53) 57),(R Z4529 u103 103)⟩,⟨⟨(R u86 Z1113 86),Z7005,(R u86 Z1113 86),(R u86 Z1113 86)⟩,(R u42 Z2151 42),Z3574,(R Z5220 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,(R (R Z7052 u64 64) u128 128),Z1162,Z1162⟩,(R Z2318 u47 47),Z3675⟩,⟨⟨(R Z328 u79 79),(R Z5484 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7430,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2576,Z3881⟩,⟨⟨Z599,(R Z5686 u127 127),Z599,Z599⟩,⟨Z1761,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1761,Z1761⟩,(R u53 Z2809 53),(R Z4362 u91 91)⟩,⟨⟨(R u86 Z901 86),(R (R Z6805 u64 64) u128 128),(R u86 Z901 86),(R u86 Z901 86)⟩,Z1972,Z3319,(R (R Z4620 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5338,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1202 32),(R (R Z7151 u64 64) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2356,Z3729⟩,⟨⟨(R u68 Z366 68),(R Z5521 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1553,Z7475,Z1553,Z1553⟩,Z2678,Z4208⟩,⟨⟨(R u78 Z686 78),(R Z5736 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u4 Z1825 4),(R (R Z7781 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2892,(R Z4404 u115 115)⟩,⟨⟨(R u4 Z982 4),Z6892,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2044,Z3378,Z4668⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5396 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1302,Z7234,Z1302,Z1302⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3786⟩,⟨⟨(R u42 Z456 42),(R Z5561 u115 115),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1571,(R (R Z7538 u64 64) u128 128),Z1571,Z1571⟩,(R u53 Z2729 53),Z4266⟩,⟨⟨(R u78 Z704 78),Z5819,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1864 68),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 (R u42 Z2952 42) 57),(R Z4496 u115 115)⟩,⟨⟨Z1023,(R Z6943 u47 47),Z1023,Z1023⟩,(R Z2080 u103 103),Z3491,(R (R Z4706 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5443 u91 91) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1394,Z7288,Z1394,Z1394⟩,Z2485,Z3835⟩,⟨⟨(R u4 Z555 4),Z5582,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1623 32),(R (R Z7651 u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2758 53),(R Z4310 u127 127)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5855 u115 115),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1938,(R (R (R Z7850 u47 47) u64 64) u128 128),Z1938,Z1938⟩,(R Z3179 u64 64),(R Z4537 u103 103)⟩,⟨⟨(R u86 Z1118 86),(R (R Z7015 u64 64) u128 128),(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R u42 Z2161 42),Z3586,Z5227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5233,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1126 86),(R (R Z7026 u64 64) u128 128),(R u86 Z1126 86),(R u86 Z1126 86)⟩,(R (R Z2215 u47 47) u59 59),Z3595⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z5452 u91 91),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u124 Z1436 124),(R Z7304 u47 47),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2495,Z3861⟩,⟨⟨(R u4 Z566 4),(R (R Z5662 u103 103) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R (R Z7681 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2782 117),(R Z4321 u91 91)⟩,⟨⟨(R u65 Z840 65),Z6065,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1948,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5320 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,Z7084,Z1172,Z1172⟩,(R (R Z2342 u105 105) u125 125),Z3691⟩,⟨⟨(R u4 Z335 4),(R Z5490 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1507,(R (R Z7452 u64 64) u128 128),Z1507,Z1507⟩,(R (R Z2607 u113 113) u122 122),Z3886⟩,⟨⟨(R u78 Z633 78),Z5696,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1770,(R (R Z7747 u64 64) u128 128),Z1770,Z1770⟩,(R u53 Z2820 53),Z4373⟩,⟨⟨Z938,(R Z6845 u47 47),Z938,Z938⟩,Z1984,Z3341,(R Z4629 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5356,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1215,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1215,Z1215⟩,Z2376,Z3738⟩,⟨⟨(R u68 Z377 68),Z5530,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1558 32),(R Z7483 u47 47),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u124 Z2707 124),(R Z4233 u115 115)⟩,⟨⟨(R u78 Z691 78),(R (R Z5752 u103 103) u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1837 4),(R (R Z7790 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2907 u128 128),Z4416⟩,⟨⟨(R u4 Z990 4),Z6909,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2056,Z3413,Z4677⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5410 u115 115),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1328,(R Z7262 u47 47),Z1328,Z1328⟩,Z2465,Z3803⟩,⟨⟨Z493,(R Z5567 u115 115),Z493,Z493⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z7596 u64 64) u128 128),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,(R u117 Z2737 117),Z4281⟩,⟨⟨(R u15 Z711 15),(R Z5830 u115 115),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u53 Z1885 53),(R Z7827 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u124 (R u123 Z3086 123) 124),Z4508⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z6981 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R u57 Z2095 57),Z3540,(R Z4729 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5257 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,(R (R Z7033 u64 64) u128 128),Z1151,Z1151⟩,(R u42 Z2246 42),Z3615⟩,⟨⟨(R u78 Z269 78),(R (R Z5460 u91 91) u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1469,(R (R Z7361 u64 64) u128 128),Z1469,Z1469⟩,(R Z2503 u128 128),Z3874⟩,⟨⟨(R u68 Z581 68),(R Z5678 u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1718,Z7695,Z1718,Z1718⟩,(R u117 (R u86 Z2786 86) 117),(R Z4344 u91 91)⟩,⟨⟨(R Z885 u22 22),(R (R Z6730 u64 64) u128 128),(R Z885 u22 22),(R Z885 u22 22)⟩,Z1952,(R (R Z3209 u122 122) u125 125),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5329 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1179,(R (R Z7117 u64 64) u128 128),Z1179,Z1179⟩,(R (R Z2347 u105 105) u125 125),Z3710⟩,⟨⟨(R u4 Z345 4),(R Z5495 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z7460 u64 64) u128 128),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,(R Z2634 u59 59),(R Z3954 u115 115)⟩,⟨⟨(R u78 Z679 78),(R Z5704 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z7762 u64 64) u128 128),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,Z2859,(R Z4385 u107 107)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z6862 u64 64) u128 128),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,(R Z2003 u47 47),Z3355,Z4642⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5366 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1233 u96 96),(R Z7185 u47 47),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u78 Z2383 78),Z3758⟩,⟨⟨(R u1 Z389 1),(R (R Z5537 u103 103) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1562 32),(R (R Z7488 u64 64) u128 128),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2721 53),Z4248⟩,⟨⟨(R u78 Z696 78),(R Z5798 u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1853 68),(R (R Z7796 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2911 u128 128),(R Z4472 u103 103)⟩,⟨⟨(R u68 Z1006 68),Z6917,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2071,Z3422,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5417 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1339 u89 89) u122 122),Z7274,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R (R Z2475 u47 47) u64 64),Z3826⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5572 u115 115),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1609 32),(R (R Z7604 u64 64) u128 128),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u117 Z2745 117),(R Z4293 u115 115)⟩,⟨⟨(R u15 Z719 15),Z5841,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 Z1914 117),(R (R Z7836 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z4520 u103 103) u107 107)⟩,⟨⟨(R u117 Z1067 117),Z7001,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u42 Z2147 42),Z3566,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5291 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,Z7044,Z1158,Z1158⟩,(R (R Z2290 u106 106) u107 107),Z3651⟩,⟨⟨(R u15 Z296 15),(R (R Z5479 u91 91) u107 107),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1476,(R (R Z7394 u64 64) u128 128),Z1476,Z1476⟩,(R u57 (R u53 Z2512 53) 57),Z3878⟩,⟨⟨(R u68 Z589 68),(R Z5682 u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1744,Z7710,Z1744,Z1744⟩,Z2806,(R Z4354 u91 91)⟩,⟨⟨(R Z890 u22 22),Z6789,(R Z890 u22 22),(R Z890 u22 22)⟩,Z1964,(R (R Z3235 u47 47) u64 64),(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z88,Z5334,Z88,Z88⟩,⟨(R u32 Z1187 32),Z7141,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2351,Z3719⟩,⟨⟨(R u4 Z352 4),(R Z5504 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1544 86),Z7470,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2667,(R Z4194 u91 91)⟩,⟨⟨(R u78 Z683 78),(R Z5730 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z7768 u64 64) u128 128),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,(R Z2883 u64 64),Z4396⟩,⟨⟨(R u4 Z976 4),(R (R Z6880 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2038,Z3373,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5389 u107 107) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1288,Z7198,Z1288,Z1288⟩,(R u78 Z2390 78),Z3778⟩,⟨⟨(R u65 Z418 65),(R (R Z5558 u107 107) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,Z7514,Z1566,Z1566⟩,(R u53 Z2725 53),Z4257⟩,⟨⟨(R u78 Z701 78),(R Z5812 u107 107),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u68 Z1860 68),(R (R Z7811 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2928 57),Z4489⟩,⟨⟨(R u68 Z1013 68),Z6933,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2077 u103 103),Z3467,(R Z4702 u115 115)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5427 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1364 u59 59),(R Z7280 u47 47),(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2481,Z3830⟩,⟨⟨(R u4 Z548 4),(R Z5577 u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1617 32),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2754 53),Z4306⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5848,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1935,(R Z7843 u47 47),Z1935,Z1935⟩,(R u57 (R u53 Z3123 53) 57),(R Z4532 u103 103)⟩,⟨⟨(R u86 Z1114 86),(R Z7006 u47 47),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u42 Z2154 42),Z3575,(R (R Z5221 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5297 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,Z7073,Z1163,Z1163⟩,(R Z2319 u47 47),Z3677⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5486 u91 91),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z7433 u64 64) u128 128),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2581,Z3882⟩,⟨⟨(R u15 Z611 15),Z5689,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1762 u106 106),(R Z7738 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2810 53),(R Z4363 u91 91)⟩,⟨⟨(R u86 Z908 86),Z6825,(R u86 Z908 86),(R u86 Z908 86)⟩,Z1973,Z3321,Z4624⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5339 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1205 u22 22),(R (R Z7166 u64 64) u128 128),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u42 Z2359 42),Z3732⟩,⟨⟨(R u68 Z367 68),(R Z5523 u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1554 32),(R Z7476 u47 47),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2692 u60 60),(R Z4212 u103 103)⟩,⟨⟨(R u78 Z687 78),(R (R Z5737 u103 103) u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1827 4),Z7783,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2895,Z4405⟩,⟨⟨(R u4 Z984 4),(R (R Z6900 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2046,Z3380,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5399,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1305,(R (R Z7237 u64 64) u128 128),Z1305,Z1305⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3787⟩,⟨⟨(R Z461 u14 14),Z5562,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u15 Z1572 15),Z7574,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2731 53),Z4268⟩,⟨⟨(R u15 Z706 15),Z5821,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1871,(R (R Z7817 u64 64) u128 128),Z1871,Z1871⟩,(R u57 Z2953 57),Z4497⟩,⟨⟨(R u53 Z1038 53),(R (R Z6945 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2081 u103 103),Z3493,(R (R Z4708 u115 115) u127 127)⟩⟩,⟨⟨⟨Z228,(R (R Z5445 u91 91) u107 107),Z228,Z228⟩,⟨(R u32 Z1395 32),(R (R Z7289 u64 64) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2487,Z3837⟩,⟨⟨(R u4 Z557 4),(R Z5583 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z7659 u64 64) u128 128),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2759 53),(R Z4311 u127 127)⟩,⟨⟨(R u78 Z797 78),(R Z5862 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1939,(R (R Z7851 u64 64) u128 128),Z1939,Z1939⟩,(R Z3180 u64 64),(R Z4538 u103 103)⟩,⟨⟨(R u86 Z1119 86),(R Z7019 u47 47),(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R u42 Z2162 42),Z3589,Z5228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5234 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1127 86),(R Z7028 u47 47),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2242,Z3596⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z5453 u91 91) u127 127),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7306 u64 64) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2498,Z3866⟩,⟨⟨(R u68 Z574 68),(R Z5672 u107 107),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),(R (R Z7684 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 (R u86 Z2783 86) 117),(R Z4322 u91 91)⟩,⟨⟨(R u65 Z843 65),Z6581,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1949,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4552 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5321 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1176,Z7085,Z1176,Z1176⟩,(R (R Z2344 u105 105) u125 125),Z3692⟩,⟨⟨(R u4 Z339 4),(R Z5492 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1513 32),Z7453,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R (R Z2608 u113 113) u122 122),(R Z3914 u91 91)⟩,⟨⟨(R u78 Z634 78),(R Z5700 u115 115),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1776,(R (R Z7753 u64 64) u128 128),Z1776,Z1776⟩,(R u53 Z2821 53),Z4374⟩,⟨⟨Z940,(R (R Z6847 u64 64) u128 128),Z940,Z940⟩,Z1990,Z3351,(R Z4632 u115 115)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5361,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1218,Z7173,Z1218,Z1218⟩,Z2377,Z3739⟩,⟨⟨(R u68 Z378 68),(R Z5531 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z7484,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u124 Z2709 124),(R Z4234 u115 115)⟩,⟨⟨(R u78 Z693 78),(R Z5792 u107 107),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1838 4),Z7792,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2908,(R Z4417 u127 127)⟩,⟨⟨(R u68 Z999 68),Z6913,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2067,Z3415,Z4678⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5411 u115 115) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1335 u89 89),(R (R Z7264 u64 64) u128 128),(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2467,Z3805⟩,⟨⟨(R u15 Z500 15),Z5568,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z7597,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u117 Z2740 117),Z4282⟩,⟨⟨(R u15 Z713 15),Z5833,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1903 117),(R (R Z7829 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u124 (R u123 Z3087 123) 124),(R Z4509 u127 127)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R u42 Z2141 42),Z3547,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5266 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1153,Z1153⟩,(R Z2267 u60 60),Z3617⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z5462 u91 91) u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1470,(R Z7367 u47 47),Z1470,Z1470⟩,(R Z2504 u128 128),Z3875⟩,⟨⟨(R u68 Z583 68),(R (R Z5679 u107 107) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u42 Z1723 42),(R (R Z7696 u64 64) u128 128),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u117 Z2787 117),(R Z4346 u91 91)⟩,⟨⟨(R Z887 u22 22),Z6733,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1955,(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5331 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1180,Z7120,Z1180,Z1180⟩,Z2348,Z3712⟩,⟨⟨(R u4 Z346 4),(R Z5497 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1535 86),Z7462,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R Z2635 u59 59),Z3958⟩,⟨⟨(R u78 Z680 78),(R Z5707 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z7763 u47 47),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,Z2878,(R Z4388 u107 107)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R Z6868 u64 64) u128 128),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2030,Z3357,Z4644⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5371 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),(R (R Z7187 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u78 Z2384 78),Z3759⟩,⟨⟨(R u1 Z392 1),(R Z5540 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7492,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u53 Z2722 53),(R Z4250 u127 127)⟩,⟨⟨(R u78 Z698 78),(R Z5800 u107 107),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1854 68),Z7797,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2917 57),Z4481⟩,⟨⟨(R u68 Z1008 68),Z6923,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2072,Z3424,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5419 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1349,(R Z7275 u47 47),Z1349,Z1349⟩,(R (R Z2477 u47 47) u64 64),Z3827⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z5573,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u32 Z1611 32),(R (R Z7611 u64 64) u128 128),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2751 117),(R Z4296 u115 115)⟩,⟨⟨(R u15 Z722 15),(R Z5842 u127 127),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 Z1917 117),(R Z7837 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4524 u103 103)⟩,⟨⟨(R u86 Z1103 86),Z7003,(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R u42 Z2148 42),Z3569,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5292,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,Z7048,Z1160,Z1160⟩,Z2295,Z3671⟩,⟨⟨(R u15 Z301 15),(R Z5481 u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u57 (R u53 Z2518 53) 57),Z3879⟩,⟨⟨(R u68 Z590 68),Z5683,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1750,Z7728,Z1750,Z1750⟩,(R u53 Z2807 53),(R Z4356 u91 91)⟩,⟨⟨(R u86 Z895 86),(R (R Z6792 u64 64) u128 128),(R u86 Z895 86),(R u86 Z895 86)⟩,Z1968,(R (R Z3237 u47 47) u59 59),(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5335 u115 115),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z7144 u64 64) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u42 Z2353 42),Z3722⟩,⟨⟨(R u68 Z361 68),(R (R Z5505 u91 91) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u78 Z1545 78),(R Z7471 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2672,Z4198⟩,⟨⟨(R u78 Z684 78),(R (R Z5731 u103 103) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1818,(R (R Z7775 u64 64) u128 128),Z1818,Z1818⟩,(R Z2884 u64 64),Z4400⟩,⟨⟨(R u4 Z978 4),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2039,Z3375,(R Z4653 u115 115)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5390,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1299,(R Z7199 u47 47),Z1299,Z1299⟩,(R u78 Z2394 78),Z3780⟩,⟨⟨(R u65 Z424 65),Z5559,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1567 15),Z7527,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u53 Z2726 53),Z4260⟩,⟨⟨(R u78 Z702 78),(R (R Z5813 u107 107) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u68 Z1862 68),(R Z7812 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R u57 Z2929 57) u59 59),(R Z4493 u115 115)⟩,⟨⟨(R u68 Z1015 68),Z6937,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2078 u103 103),Z3488,(R Z4704 u115 115)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5429 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1366 u59 59),(R (R Z7282 u64 64) u128 128),(R Z1366 u59 59),(R Z1366 u59 59)⟩,Z2482,Z3831⟩,⟨⟨(R u4 Z551 4),(R Z5579 u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1618 32),Z7639,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2755 53),Z4308⟩,⟨⟨Z758,(R Z5849 u127 127),Z758,Z758⟩,⟨Z1936,(R (R Z7845 u64 64) u128 128),Z1936,Z1936⟩,Z3158,(R (R Z4533 u103 103) u115 115)⟩,⟨⟨(R u86 Z1115 86),(R (R Z7008 u64 64) u128 128),(R u86 Z1115 86),(R u86 Z1115 86)⟩,(R u42 Z2157 42),Z3577,Z5223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5301,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1164,Z7077,Z1164,Z1164⟩,Z2320,Z3684⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5487 u91 91) u127 127),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1500,Z7440,Z1500,Z1500⟩,Z2582,Z3883⟩,⟨⟨(R u15 Z615 15),Z5691,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1763 u106 106),(R (R Z7740 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2817 53),(R Z4364 u91 91)⟩,⟨⟨Z914,(R (R Z6828 u64 64) u128 128),Z914,Z914⟩,Z1974,Z3331,Z4625⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5352 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1209 86),(R Z7167 u47 47),(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R u42 Z2360 42),Z3733⟩,⟨⟨(R u68 Z371 68),Z5525,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1555 32),(R (R Z7478 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u124 Z2703 124),Z4222⟩,⟨⟨(R u78 Z688 78),(R Z5741 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1828 4),(R (R Z7786 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2901,Z4406⟩,⟨⟨(R u4 Z986 4),Z6901,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2052,Z3382,(R Z4673 u115 115)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5401,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1310,(R (R Z7256 u64 64) u128 128),Z1310,Z1310⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3789⟩,⟨⟨(R u78 Z472 78),Z5564,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1573 15),(R (R Z7577 u64 64) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2732 53),(R Z4270 u103 103)⟩,⟨⟨(R u15 Z707 15),(R Z5822 u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1874 53),(R (R Z7822 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 (R u42 Z2954 42) 57),Z4498⟩,⟨⟨(R u53 Z1041 53),(R (R Z6958 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2082,Z3495,Z4714⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R Z5446 u91 91),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1406 32),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2489,Z3840⟩,⟨⟨(R u4 Z560 4),(R Z5586 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z7666 u64 64) u128 128),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u53 Z2761 53),(R Z4313 u91 91)⟩,⟨⟨(R u78 Z799 78),(R Z5864 u115 115),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1942,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1942,Z1942⟩,(R Z3181 u64 64),(R Z4540 u103 103)⟩,⟨⟨(R u86 Z1123 86),(R (R Z7021 u64 64) u128 128),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2198,Z3591,Z5229⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19517 ok19517)
