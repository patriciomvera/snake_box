import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s17865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263037837370) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 8560081971703559094304) (lf 7046766631) (lf 7046766631)) (lf 14966964382) (lf 3391869)) (node (node (lf 42334217707533) (lf 7674638245168773726220) (lf 42334217707533) (lf 42334217707533)) (node (lf 131953274978448) (lf 8191291208715307974694) (lf 131953274978448) (lf 131953274978448)) (lf 8523751535) (lf 8926494774)) (node (node (lf 711652314142883974) (lf 846759203250028564) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1026930679425286276) (lf 1153035866970128452) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1720444884832075870) (lf 783713204902936606)) (node (node (lf 88521357615255) (lf 8191102048734865047574) (lf 88521357615255) (lf 88521357615255)) (lf 8781587041621250719886) (lf 3473717) (lf 131949717749804))) (node (node (node (lf 1335435) (lf 1080977167783477326) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 7674728328156437577760) (lf 15637881001) (lf 15637881001)) (lf 107598678076773038304280612) (lf 86870479028254)) (node (node (lf 7600842263877932630150) (lf 1153043559793541132) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366241058964) (lf 8560262124484747264048) (lf 103366241058964) (lf 103366241058964)) (lf 13577312604388730732592) (lf 9060712524)) (node (node (lf 10805780631) (lf 8560036929110215540756) (lf 10805780631) (lf 10805780631)) (lf 5436416069) (lf 3326217) (lf 86869875015710)) (node (node (lf 122606218043535) (lf 8191237156723686408214) (lf 122606218043535) (lf 122606218043535)) (lf 131955422773448) (lf 3522881) (lf 95665968349230))) (node (node (node (lf 188423) (lf 125352782102618) (lf 188423) (lf 188423)) (node (lf 11142328842871013457934) (lf 8560036937906308562980) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 132506789388489) (lf 125351036813319)) (node (node (lf 11879456911) (lf 6493974567954688507918) (lf 11879456911) (lf 11879456911)) (node (lf 1414197357163397146) (lf 8191291218610912624696) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 9445818464107209818288) (lf 131950455947350)) (node (node (lf 12550627467) (lf 999903580813770772) (lf 12550627467) (lf 12550627467)) (lf 1663051) (lf 3211543) (lf 98962086723628)) (node (node (lf 2617548835) (lf 1153009475872096282) (lf 2617548835) (lf 2617548835)) (lf 12617996333166656897046) (lf 3277145) (lf 98964503232564))) (node (node (node (lf 1384593) (lf 1153002877862707212) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 7969786164642314584102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1941675) (lf 1026919680013271092)) (node (node (lf 1243006692703223812) (lf 104466222268430) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 21475295280) (lf 999917877149286488) (lf 21475295280) (lf 21475295280)) (lf 1908921) (lf 1080989262411497479)) (node (node (lf 1220749) (lf 855768601662275606) (lf 1220749) (lf 1220749)) (lf 52232238784527) (lf 3309863) (lf 6040420396)) (node (node (lf 1368103) (lf 1153040262198132762) (lf 1368103) (lf 1368103)) (lf 6376054863) (lf 3309929) (lf 125352647884854)))) (node (node (node (node (lf 548871) (lf 102263038115898) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 8560118000500578123808) (lf 3825606697) (lf 3825606697)) (lf 6376071201) (lf 3506557)) (node (node (lf 1171471) (lf 8560117989505461846028) (lf 1171471) (lf 1171471)) (node (lf 3691405347) (lf 1153043561538371622) (lf 3691405347) (lf 3691405347)) (lf 8523735119) (lf 102263641784378)) (node (node (lf 86871553228934) (lf 1153003977911222292) (lf 86871553228934) (lf 86871553228934)) (node (lf 98531217821732469624815622) (lf 8560226107782356140102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2105584) (lf 86867458834462)) (node (node (lf 88521357582479) (lf 7969786155846221561878) (lf 88521357582479) (lf 88521357582479)) (lf 1712209) (lf 3211577) (lf 95663552036910))) (node (node (node (lf 1597603) (lf 113258154393678) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 8191246169420499304480) (lf 3959791659) (lf 3959791659)) (lf 128108474179749) (lf 86870479323166)) (node (node (lf 1140973581) (lf 5903633721598635327502) (lf 1140973581) (lf 1140973581)) (node (lf 1396146674501828630) (lf 1153049059767681072) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 132507191877809) (lf 9060728908)) (node (node (lf 12416393365) (lf 8560081965106489327636) (lf 12416393365) (lf 12416393365)) (lf 7047094345) (lf 3326221) (lf 1026907584781385758)) (node (node (lf 8191075032088930599054) (lf 1153035863883120662) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1080978823360086160) (lf 3342661) (lf 98962086920244))) (node (node (node (lf 1237127) (lf 125352782299236) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 104466222448676) (lf 97318524477583) (lf 97318524477583)) (lf 16175145129) (lf 8456077317)) (node (node (lf 14026940557) (lf 7674566188674247294990) (lf 14026940557) (lf 14026940557)) (node (lf 104466222637226) (lf 114361961513040) (lf 104466222637226) (lf 104466222637226)) (lf 958547) (lf 9060728918)) (node (node (lf 10403094669) (lf 7969885233938512265236) (lf 10403094669) (lf 10403094669)) (lf 6107521091) (lf 3162395) (lf 5100716076)) (node (node (lf 93469629776035) (lf 8191147086930162090010) (lf 93469629776035) (lf 93469629776035)) (lf 1777865) (lf 3440987) (lf 8322121782))) (node (node (node (lf 1646761) (lf 8191029985643268849676) (lf 1646761) (lf 1646761)) (node (lf 7583703087) (lf 8191183122324250886182) (lf 7583703087) (lf 7583703087)) (lf 130857723052202) (lf 98965107212340)) (node (node (lf 12147925139) (lf 999903580411117582) (lf 12147925139) (lf 12147925139)) (node (lf 4765294659) (lf 140752388063326) (lf 4765294659) (lf 4765294659)) (lf 17248755897) (lf 131950455947366)) (node (node (lf 1302559) (lf 6125039690877872898070) (lf 1302559) (lf 1302559)) (lf 114912858300559) (lf 3440941) (lf 8456339500)) (node (node (lf 88858040197222780681601030) (lf 6493992592248802672672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6375989279) (lf 3408241) (lf 8456732726)))) (node (node (node (node (lf 286739) (lf 8456421452) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 999902482107449376) (lf 11879653543) (lf 11879653543)) (lf 193520355442720) (lf 3408255)) (node (node (lf 81605370723245044590043142) (lf 1044938477039058956) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11363716797751741530148) (lf 999902483181191216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 16175194287) (lf 102263642112058)) (node (node (lf 5972893719) (lf 6493974571253223391252) (lf 5972893719) (lf 5972893719)) (node (lf 109964519030918) (lf 1153043563685855302) (lf 109964519030918) (lf 109964519030918)) (lf 3514795) (lf 837756398149779486)) (node (node (lf 122606352326799) (lf 891816090379272214) (lf 122606352326799) (lf 122606352326799)) (lf 5436448841) (lf 3473723) (lf 95665833820206))) (node (node (node (lf 303109) (lf 8456454230) (lf 303109) (lf 303109)) (node (lf 11745452171) (lf 8191291205416773091360) (lf 11745452171) (lf 11745452171)) (lf 127558718357668) (lf 8926101548)) (node (node (lf 2214731789) (lf 8191029986742780477454) (lf 2214731789) (lf 2214731789)) (node (lf 3825655833) (lf 999902483718062136) (lf 3825655833) (lf 3825655833)) (lf 132507057660081) (lf 113258758193230)) (node (node (lf 14564139161) (lf 104466222317588) (lf 14564139161) (lf 14564139161)) (lf 14564270279) (lf 3260687) (lf 1080950780309930014)) (node (node (lf 2214846481) (lf 1153043560464629782) (lf 2214846481) (lf 2214846481)) (lf 1777813) (lf 3457357) (lf 927840486130565172))) (node (node (node (lf 335889) (lf 5903597691702104670220) (lf 335889) (lf 335889)) (node (lf 105015105904783) (lf 140750106165284) (lf 105015105904783) (lf 105015105904783)) (lf 892971) (lf 95666572050478)) (node (node (lf 1204243) (lf 1153009475066789902) (lf 1204243) (lf 1204243)) (node (lf 104466155389082) (lf 17181425852) (lf 104466155389082) (lf 104466155389082)) (lf 13651140117477859147826) (lf 131950321729626)) (node (node (lf 1269901) (lf 8191327227616722354196) (lf 1269901) (lf 1269901)) (lf 113263322349706) (lf 3408159) (lf 6845546540)) (node (node (lf 88255274378863047984037892) (lf 104466222366746) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12765696389844702937114) (lf 3318163) (lf 6845808694))) (node (node (node (lf 1812045835) (lf 6051252709085342334988) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 999902482510102566) (lf 7583703057) (lf 7583703057)) (lf 7584194605) (lf 8926101558)) (node (node (lf 12147957909) (lf 8191246159524894654478) (lf 12147957909) (lf 12147957909)) (node (lf 111063963566275) (lf 140750777466950) (lf 111063963566275) (lf 111063963566275)) (lf 1040507) (lf 131950456045680)) (node (node (lf 18144022421519) (lf 855771900197208086) (lf 18144022421519) (lf 18144022421519)) (lf 131405666967695) (lf 3440943) (lf 8456421420)) (node (node (lf 783718705347707014) (lf 6494001599448057430048) (lf 783718705347707014) (lf 783718705347707014)) (lf 52232909938719) (lf 3424627) (lf 102263037722682)))) (node (node (node (node (lf 1204359) (lf 8322334796) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 972881983854805024) (lf 12416524453) (lf 12416524453)) (lf 843875) (lf 3539327)) (node (node (lf 113810124955787) (lf 1153029266142167052) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973625493) (lf 1153029268558086192) (lf 101716973625493) (lf 101716973625493)) (lf 13577312605488510992464) (lf 9060532300)) (node (node (lf 3825475609) (lf 8191075026037589147668) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 1153043564356943952) (lf 4899528773) (lf 4899528773)) (lf 3211529) (lf 86869874933790)) (node (node (lf 105014032031887) (lf 140750106050582) (lf 105014032031887) (lf 105014032031887)) (lf 7583965257) (lf 3375425) (lf 95665833852974))) (node (node (node (lf 1351813) (lf 131949717749846) (lf 1351813) (lf 1351813)) (node (lf 11068532859376786292748) (lf 1153040262600785952) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1908841) (lf 8926183468)) (node (node (lf 5436088337) (lf 855768601125404686) (lf 5436088337) (lf 5436088337)) (node (lf 101716906541208) (lf 1044939579503476792) (lf 101716906541208) (lf 101716906541208)) (lf 141303419117745) (lf 113258758389838)) (node (node (lf 10404224882845061103626) (lf 1044938477575929876) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 15638012101) (lf 3277077) (lf 95665833492524)) (node (node (lf 10805829785) (lf 855771900465643546) (lf 10805829785) (lf 10805829785)) (lf 52232775720983) (lf 3260753) (lf 1080962874132348980))) (node (node (node (lf 1253511) (lf 6051198665889813790732) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 1153040262869221412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 614443) (lf 95666572345390)) (node (node (lf 10134659219) (lf 7674638246268285353998) (lf 10134659219) (lf 10134659219)) (node (lf 12819316910) (lf 999907981544636486) (lf 12819316910) (lf 12819316910)) (lf 2105577) (lf 8926511194)) (node (node (lf 12684894349) (lf 1153049057888632852) (lf 12684894349) (lf 12684894349)) (lf 12249124497688531386436) (lf 3227941) (lf 102261426962476)) (node (node (lf 125906229469349) (lf 1044939577490210842) (lf 125906229469349) (lf 125906229469349)) (lf 6376087639) (lf 3514795) (lf 6845841462))) (node (node (node (lf 13624254603) (lf 8191075021639542636556) (lf 13624254603) (lf 13624254603)) (node (lf 97318457376912) (lf 1044939578295517222) (lf 97318457376912) (lf 97318457376912)) (lf 8389500973) (lf 125353251864630)) (node (node (lf 47832447049751) (lf 1153040261392826382) (lf 47832447049751) (lf 47832447049751)) (node (lf 11953940559313576148996) (lf 999917877283504216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1711436586065756268) (lf 86866519228446)) (node (node (lf 52228882915351) (lf 8560009908611962896406) (lf 52228882915351) (lf 52228882915351)) (lf 122609439662223) (lf 3244337) (lf 8322236460)) (node (node (lf 1384489) (lf 6789194540624220913696) (lf 1384489) (lf 1384489)) (lf 69825364418639) (lf 3449251) (lf 102263037804602))))) (node (node (node (node (node (lf 90119) (lf 1026922978078392378) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 1153018272367902752) (lf 3288670245) (lf 3288670245)) (lf 1826974) (lf 3416479)) (node (node (lf 9887652990688889487364) (lf 8191147079233580695564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 1153035864956862502) (lf 3691421747) (lf 3691421747)) (lf 8523735143) (lf 9060712502)) (node (node (lf 711652314142883974) (lf 855766402504769556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 47834058006599) (lf 1153043563551637572) (lf 47834058006599) (lf 47834058006599)) (lf 210015244730478) (lf 810734800385507358)) (node (node (lf 88521357615247) (lf 8560036930209727168534) (lf 88521357615247) (lf 88521357615247)) (lf 8781650092566125297806) (lf 3522869) (lf 131949851967532))) (node (node (node (lf 1597579) (lf 113258154082382) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 8191237162221244547104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 107598678076771388835266596) (lf 86870479126558)) (node (node (lf 7600842271574581174406) (lf 1153049057351761932) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 846777897163456660) (lf 1153040263674527792) (lf 846777897163456660) (lf 846777897163456660)) (lf 132507192074449) (lf 8456339461)) (node (node (lf 12416393367) (lf 6789194534027151147028) (lf 12416393367) (lf 12416393367)) (lf 5973286981) (lf 3195149) (lf 1080950779504443422)) (node (node (lf 122608365592727) (lf 8191246163922941165590) (lf 122608365592727) (lf 122608365592727)) (lf 114912791167120) (lf 3547567) (lf 98962086740020))) (node (node (node (lf 319495) (lf 131949717749850) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 1153018272636338212) (lf 97318524510375) (lf 97318524510375)) (lf 132506789388457) (lf 131950321729580)) (node (node (lf 14026940559) (lf 846764700405596174) (lf 14026940559) (lf 14026940559)) (node (lf 11585104749883086422042) (lf 1153035866164822072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9445818464106941382832) (lf 8926494806)) (node (node (lf 10805797005) (lf 1044939577087557652) (lf 10805797005) (lf 10805797005)) (lf 5302231115) (lf 3227927) (lf 1026919677798285356)) (node (node (lf 11208532131) (lf 8560036932408750424090) (lf 11208532131) (lf 11208532131)) (lf 1777753) (lf 3293529) (lf 5771984950))) (node (node (node (lf 1646737) (lf 5682272791614206427148) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 8191147093527231856678) (lf 1450033) (lf 1450033)) (lf 1958091) (lf 1026919680147488820)) (node (node (lf 10182836929063844724740) (lf 999902480899489806) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 21475295264) (lf 1044953873423073368) (lf 21475295264) (lf 21475295264)) (lf 1777849) (lf 125353252061284)) (node (node (lf 1548437) (lf 7305604289999667413014) (lf 1548437) (lf 1548437)) (lf 52232104501263) (lf 3326247) (lf 6845726764)) (node (node (lf 30239724216359) (lf 1153043560733065242) (lf 30239724216359) (lf 30239724216359)) (lf 8523604055) (lf 3457387) (lf 125352782102582)))) (node (node (node (node (lf 155659) (lf 113255469662284) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 1153022670414479392) (lf 7046832169) (lf 7046832169)) (lf 6376005665) (lf 3539325)) (node (node (lf 81604190059559036492267526) (lf 1153022669072302092) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691405331) (lf 8560118009296671146032) (lf 3691405331) (lf 3691405331)) (lf 8523735087) (lf 102263641817146)) (node (node (lf 1677910037) (lf 855768601528057876) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821735768226848774) (lf 1153035867104346182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3227907) (lf 86869740535838)) (node (node (lf 105014166282391) (lf 8191147084731138834454) (lf 105014166282391) (lf 105014166282391)) (lf 5436465229) (lf 3309881) (lf 95665833738286))) (node (node (node (lf 7158066364012550996100) (lf 125351037190230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 8560181050895361425440) (lf 3959808043) (lf 3959808043)) (lf 130307497435301) (lf 95666571690028)) (node (node (lf 2214731791) (lf 846759202847375374) (lf 2214731791) (lf 2214731791)) (node (lf 1515577) (lf 104466222612536) (lf 1515577) (lf 1515577)) (lf 132507057856721) (lf 113258758062158)) (node (node (lf 14563877013) (lf 1153018271562596372) (lf 14563877013) (lf 14563877013)) (lf 7047159881) (lf 3162383) (lf 1026907584915603486)) (node (node (lf 8191210140627843104918) (lf 8191327228716233981974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 131955422724240) (lf 3211591) (lf 1026919677798481972))) (node (node (node (lf 1368199) (lf 8456732774) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 936852087592583204) (lf 105015240155279) (lf 105015240155279)) (lf 1080992018976014504) (lf 8456077319)) (node (node (lf 11879587985) (lf 7969714093854136991758) (lf 11879587985) (lf 11879587985)) (node (lf 104466222637210) (lf 118760008024152) (lf 104466222637210) (lf 104466222637210)) (lf 958515) (lf 125353251864666)) (node (node (lf 12684845205) (lf 7969930269934786052116) (lf 12684845205) (lf 12684845205)) (lf 6107521035) (lf 3195163) (lf 5771804716)) (node (node (lf 1351717) (lf 1153018271965249562) (lf 1351717) (lf 1351717)) (lf 1777817) (lf 3473755) (lf 8456339510))) (node (node (node (lf 7379454317793767374980) (lf 5903651734897633214476) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288703017) (lf 8560118003799113007142) (lf 3288703017) (lf 3288703017)) (lf 1941613) (lf 98964502642693)) (node (node (lf 1220755) (lf 1044939576684904462) (lf 1220755) (lf 1220755)) (node (lf 13356277955) (lf 140753059151976) (lf 13356277955) (lf 13356277955)) (lf 15638143161) (lf 9060712550)) (node (node (lf 18144022454295) (lf 6493974572352735019030) (lf 18144022454295) (lf 18144022454295)) (lf 122609573945543) (lf 3457325) (lf 113258019799084)) (node (node (lf 88859811084653856798556166) (lf 8191093047033168429088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523603999) (lf 3457393) (lf 102260353368122)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912263244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1044938478381236256) (lf 12416524455) (lf 12416524455)) (lf 193520355377184) (lf 3441023)) (node (node (lf 96217938927759) (lf 140750105968652) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716797751741530132) (lf 140750106263600) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16040714415) (lf 9060433996)) (node (node (lf 2214797333) (lf 846764700808249364) (lf 2214797333) (lf 2214797333)) (node (lf 113263121064070) (lf 1153049061244076102) (lf 113263121064070) (lf 113263121064070)) (lf 3547567) (lf 837756400431480862)) (node (node (lf 122608365609119) (lf 972880883672088598) (lf 122608365609119) (lf 122608365609119)) (lf 62127843418185) (lf 3506491) (lf 95665968037934))) (node (node (node (lf 565253) (lf 125352782102614) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 8560226086891635212320) (lf 12550758563) (lf 12550758563)) (lf 129757741613220) (lf 5100634119)) (node (node (lf 3288473613) (lf 8559964868217642598414) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 1044938479991849016) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 141303419314385) (lf 1080977169192976462)) (node (node (lf 1269787) (lf 936852086518841364) (lf 1269787) (lf 1269787)) (lf 15638012103) (lf 3178773) (lf 86869875327006)) (node (node (lf 270367) (lf 6125039693076896153626) (lf 270367) (lf 270367)) (lf 1613973) (lf 3178833) (lf 927840487606960180))) (node (node (node (lf 598057) (lf 7674485122781442850828) (lf 598057) (lf 598057)) (node (lf 105015105872015) (lf 140750240383012) (lf 105015105872015) (lf 105015105872015)) (lf 909387) (lf 95666572148782)) (node (node (lf 1543675923) (lf 1153011674090078222) (lf 1543675923) (lf 1543675923)) (node (lf 12685107381) (lf 999906882033008708) (lf 12685107381) (lf 12685107381)) (lf 8389566565) (lf 131950455947354)) (node (node (lf 1548443) (lf 1153040261795479572) (lf 1548443) (lf 1548443)) (lf 44535388921869) (lf 3490079) (lf 8456159276)) (node (node (lf 88255274414891845003001860) (lf 999902481704796186) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12765696388194831515674) (lf 3375457) (lf 8322203702))) (node (node (node (lf 1812062219) (lf 6493974566855176880140) (lf 1812062219) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 1044938478783889446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8389501029) (lf 9060319286)) (node (node (lf 1482901) (lf 1153030365788028942) (lf 1482901) (lf 1482901)) (node (lf 1613893) (lf 972891881472720976) (lf 1613893) (lf 1613893)) (lf 1007707) (lf 131950456062064)) (node (node (lf 52229017165847) (lf 7305631311597431685142) (lf 52229017165847) (lf 52229017165847)) (lf 122609439695047) (lf 3457327) (lf 125351037190188)) (node (node (lf 92370185240710) (lf 7305658338692754096160) (lf 92370185240710) (lf 92370185240710)) (lf 69825364451407) (lf 3506547) (lf 102260621885498)))) (node (node (node (node (lf 1335431) (lf 131949851967564) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 999903581619077152) (lf 15637749925) (lf 15637749925)) (lf 1876069) (lf 86870478651422)) (node (node (lf 113811198828687) (lf 1153030365653811212) (lf 113811198828687) (lf 113811198828687)) (node (lf 103366442524836) (lf 1153030368069730352) (lf 103366442524836) (lf 103366442524836)) (lf 13577312605488510992432) (lf 131950321729612)) (node (node (lf 5972959257) (lf 1153009475469443092) (lf 5972959257) (lf 5972959257)) (node (lf 5436416071) (lf 1153049061915164752) (lf 5436416071) (lf 5436416071)) (lf 3227913) (lf 927828390697353246)) (node (node (lf 122606218076303) (lf 999903580947988502) (lf 122606218076303) (lf 122606218076303)) (lf 101553901283135817486237712) (lf 3408193) (lf 95665968070702))) (node (node (node (lf 1613957) (lf 131949851967574) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 8560289137286418513952) (lf 1433647) (lf 1433647)) (lf 57731273498665) (lf 8926216236)) (node (node (lf 5436219409) (lf 7305604285601620901902) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 140750240546872) (lf 1531963) (lf 1531963)) (lf 9445818464107210014928) (lf 8926216278)) (node (node (lf 10404368998033136959498) (lf 140750106034196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14564335817) (lf 3293461) (lf 95665967710252)) (node (node (lf 10805829777) (lf 7305631313796454940698) (lf 10805829777) (lf 10805829777)) (lf 48934106488855) (lf 3424599) (lf 98964368736308))) (node (node (node (lf 1384583) (lf 6493920523659648335884) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 1153043561404153892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 109412288176133264657432618) (lf 98965106638900)) (node (node (lf 10403111059) (lf 1153018271159943182) (lf 10403111059) (lf 10403111059)) (node (lf 12819316894) (lf 140750777450566) (lf 12819316894) (lf 12819316894)) (lf 2105561) (lf 9060728922)) (node (node (lf 1319053) (lf 5903651740395191353366) (lf 1319053) (lf 1319053)) (lf 1695823) (lf 3309861) (lf 102263037575212)) (node (node (lf 810740302977712260) (lf 140750240301082) (lf 810740302977712260) (lf 810740302977712260)) (lf 6376087631) (lf 3424613) (lf 131948912263222))) (node (node (node (lf 10403045515) (lf 8560009903114404757516) (lf 10403045515) (lf 10403045515)) (node (lf 131953275027624) (lf 140750240399398) (lf 131953275027624) (lf 131953275027624)) (lf 7315497005) (lf 9060532278)) (node (node (lf 84022336846697872777953286) (lf 1153043559927758862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11953940561512800755716) (lf 140751985426520) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 208915598884980) (lf 86868264058910)) (node (node (lf 52228882915343) (lf 1153009475603660822) (lf 52228882915343) (lf 52228882915343)) (lf 131405532684431) (lf 3309873) (lf 8456454188)) (node (node (lf 2751782949) (lf 7231916398394055458848) (lf 2751782949) (lf 2751782949)) (lf 52232641437727) (lf 3187075) (lf 102261427224634))))) (node (node (node (node (node (lf 155655) (lf 102262903717946) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 846777895753285664) (lf 3825541157) (lf 3825541157)) (lf 14966964382) (lf 3441021)) (node (node (lf 9887797105876965343236) (lf 1153018271025725452) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 8191327237512327004198) (lf 3959857203) (lf 3959857203)) (lf 7449927759) (lf 9060728886)) (node (node (lf 83573018345606) (lf 7969669061156398088212) (lf 83573018345606) (lf 83573018345606)) (node (lf 56630687948871) (lf 7969930297422576746566) (lf 56630687948871) (lf 56630687948871)) (lf 210015244730462) (lf 810734802667208734)) (node (node (lf 105014166282395) (lf 6789194535126662774806) (lf 105014166282395) (lf 105014166282395)) (lf 8781650092566125265038) (lf 3424567) (lf 8456732716))) (node (node (node (lf 1335443) (lf 1080977167783510094) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8560172043696106668064) (lf 1400875) (lf 1400875)) (lf 130307766132933) (lf 86870479306782)) (node (node (lf 7600842271574514024582) (lf 8559955861018387841038) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772698647) (lf 8560289146082511536176) (lf 31339772698647) (lf 31339772698647)) (lf 132507192074417) (lf 8926511180)) (node (node (lf 14563877015) (lf 7231916391796985692180) (lf 14563877015) (lf 14563877015)) (lf 7047028805) (lf 3244301) (lf 86869740830750)) (node (node (lf 122608365592719) (lf 1153030366324899862) (lf 122608365592719) (lf 122608365592719)) (lf 1080978823360086160) (lf 3227973) (lf 98964502659124))) (node (node (node (lf 581639) (lf 131949851967578) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 855785095276462116) (lf 97318524510351) (lf 97318524510351)) (lf 15638241449) (lf 131950455947308)) (node (node (lf 10805715085) (lf 855771899660337166) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559979) (lf 1153043562746331192) (lf 105016045559979) (lf 105016045559979)) (lf 9445818463007429755056) (lf 9060712534)) (node (node (lf 12684894363) (lf 140750240251924) (lf 12684894363) (lf 12684894363)) (lf 6107537483) (lf 3277079) (lf 98964368425004)) (node (node (lf 11476967587) (lf 1153012774407028762) (lf 11476967587) (lf 11476967587)) (lf 5973401673) (lf 3359067) (lf 6040420406))) (node (node (node (lf 1384601) (lf 5903633720499123699724) (lf 1384601) (lf 1384601)) (node (lf 3288719405) (lf 8560081975002093977638) (lf 3288719405) (lf 3288719405)) (lf 1958059) (lf 98965107032116)) (node (node (lf 1243022085866012676) (lf 1044938477173276686) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 21475229728) (lf 140751985410136) (lf 21475229728) (lf 21475229728)) (lf 17248887001) (lf 125353386295396)) (node (node (lf 1548429) (lf 8559982887014198624278) (lf 1548429) (lf 1548429)) (lf 114912858300615) (lf 3375405) (lf 131948912148524)) (node (node (lf 30239724199971) (lf 1153049058291286042) (lf 30239724199971) (lf 30239724199971)) (lf 6376054815) (lf 3285391) (lf 8322334774)))) (node (node (node (node (lf 286731) (lf 6040502348) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 104466222415904) (lf 7046897705) (lf 7046897705)) (lf 5973352481) (lf 3359103)) (node (node (lf 81605370651179753903570950) (lf 104466222252044) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 1153022671488221232) (lf 1482805) (lf 1482805)) (lf 7449731119) (lf 1026922978548154426)) (node (node (lf 2214797335) (lf 8559982885914686996500) (lf 2214797335) (lf 2214797335)) (node (lf 927851487757353094) (lf 8560262136579375169606) (lf 927851487757353094) (lf 927851487757353094)) (lf 3260675) (lf 86869874753566)) (node (node (lf 122606352326807) (lf 1153018271696814102) (lf 122606352326807) (lf 122606352326807)) (lf 62127843434573) (lf 3359035) (lf 95665967956014))) (node (node (node (lf 106501) (lf 131948912263254) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 1153030366995988512) (lf 11745452195) (lf 11745452195)) (lf 129757943210180) (lf 9060139052)) (node (node (lf 3288473615) (lf 855766402102116366) (lf 3288473615) (lf 3288473615)) (node (lf 3825655861) (lf 936852088934760504) (lf 3825655861) (lf 3825655861)) (lf 132507057856689) (lf 113258758094926)) (node (node (lf 12416458905) (lf 8560117993903508357140) (lf 12416458905) (lf 12416458905)) (lf 13490512069) (lf 3211535) (lf 86869740929054)) (node (node (lf 8191210140077751713934) (lf 1153040261929697302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 6107619411) (lf 3260743) (lf 98964368621620))) (node (node (node (lf 1630343) (lf 131949852065904) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 972880884611612708) (lf 131404458762415) (lf 131404458762415)) (lf 909421) (lf 9060728876)) (node (node (lf 14027071633) (lf 8191075022739054264334) (lf 14027071633) (lf 14027071633)) (node (lf 855787295844155546) (lf 122058542907486) (lf 855787295844155546) (lf 855787295844155546)) (lf 811091) (lf 125353386082394)) (node (node (lf 1269909) (lf 8191291198819703324692) (lf 1269909) (lf 1269909)) (lf 13893198019) (lf 3244315) (lf 6040240172)) (node (node (lf 55528894341157) (lf 8560117997202043240474) (lf 55528894341157) (lf 55528894341157)) (lf 12765696389844703002698) (lf 3490139) (lf 113256543404086))) (node (node (node (lf 1138699) (lf 8191048000041778364428) (lf 1138699) (lf 1138699)) (node (lf 3288702993) (lf 104466222465062) (lf 3288702993) (lf 3288702993)) (lf 8389533805) (lf 98964502642695)) (node (node (lf 12147957909) (lf 140750240202766) (lf 12147957909) (lf 12147957909)) (node (lf 13624713411) (lf 140750643249220) (lf 13624713411) (lf 13624713411)) (lf 140753059381432) (lf 9060728934)) (node (node (lf 18144022454287) (lf 6789122477532624715798) (lf 18144022454287) (lf 18144022454287)) (lf 114912858267791) (lf 3522861) (lf 6040502316)) (node (node (lf 88859811120682653817520134) (lf 8560027928508030550048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 52232909938767) (lf 3482023) (lf 102261427109946)))) (node (node (node (node (lf 1138821) (lf 8322236492) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 140750106132512) (lf 15637749927) (lf 15637749927)) (lf 193519952724000) (lf 3473791)) (node (node (lf 113810124972175) (lf 1044939576550686732) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916265447589) (lf 999903582692818992) (lf 103916265447589) (lf 103916265447589)) (lf 1974385) (lf 125351037075463)) (node (node (lf 3825410069) (lf 7674566191972782178324) (lf 3825410069) (lf 3825410069)) (node (lf 113263053914246) (lf 8560262142076933308496) (lf 113263053914246) (lf 113263053914246)) (lf 3383707) (lf 86867190579230)) (node (node (lf 105014032031895) (lf 999902481436360726) (lf 105014032031895) (lf 105014032031895)) (lf 7583965261) (lf 3522875) (lf 95664357457966))) (node (node (node (lf 1155205) (lf 8322334806) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1153035864554209312) (lf 26941055082509) (lf 26941055082509)) (lf 57731273252903) (lf 9060319276)) (node (node (lf 5435957261) (lf 1153003977508569102) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 140750106329144) (lf 12416622761) (lf 12416622761)) (lf 141303419314353) (lf 1080977169327194190)) (node (node (lf 50031738740763) (lf 972880883537870868) (lf 50031738740763) (lf 50031738740763)) (lf 14027399365) (lf 3195157) (lf 95662612267052)) (node (node (lf 270361) (lf 6493974574551758274586) (lf 270361) (lf 270361)) (lf 14497120404) (lf 3211601) (lf 98962087002164))) (node (node (node (lf 79791760605869320014184452) (lf 1152999579327774732) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458745999) (lf 1153029267752779812) (lf 131404458745999) (lf 131404458745999)) (lf 909355) (lf 1080959577141149742)) (node (node (lf 1812111379) (lf 846767998940528654) (lf 1812111379) (lf 1812111379)) (node (lf 12685099188) (lf 140750643232836) (lf 12685099188) (lf 12685099188)) (lf 8389566517) (lf 8926494810)) (node (node (lf 10805747853) (lf 8560289130689348747284) (lf 10805747853) (lf 10805747853)) (lf 42336231399437) (lf 3522847) (lf 102259682132012)) (node (node (lf 125905424130211) (lf 140750106083354) (lf 125905424130211) (lf 125905424130211)) (lf 104576584825607806998102042) (lf 3408225) (lf 8456421430))) (node (node (node (lf 9597722763) (lf 6789122472035066576908) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849705) (lf 140750106181670) (lf 132503030849705) (lf 132503030849705)) (lf 7315693613) (lf 8926183478)) (node (node (lf 1237015) (lf 8191291195521168441358) (lf 1237015) (lf 1237015)) (node (lf 11953832472922519257092) (lf 999913479236993104) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1007675) (lf 8926511228)) (node (node (lf 52229017165839) (lf 7969714098252183502870) (lf 52229017165839) (lf 52229017165839)) (lf 113813078204559) (lf 3522863) (lf 6845841452)) (node (node (lf 95668787273862) (lf 8191102054232423186464) (lf 95668787273862) (lf 95668787273862)) (lf 52232909873183) (lf 3539315) (lf 102261427191866)))) (node (node (node (node (lf 1597575) (lf 8456732748) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 140750240350240) (lf 12416589993) (lf 12416589993)) (lf 57731139018789) (lf 810734803405406238)) (node (node (lf 6420178585566483398790) (lf 1153035863212032012) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103366442524820) (lf 8191291214212866113584) (lf 103366442524820) (lf 103366442524820)) (lf 13577312605488510795824) (lf 131948912148487)) (node (node (lf 5973155865) (lf 8560027921910960783380) (lf 5973155865) (lf 5973155865)) (node (lf 5973286983) (lf 1153043564893814872) (lf 5973286983) (lf 5973286983)) (lf 3260681) (lf 927828393113272350)) (node (node (lf 122608365592731) (lf 1044939577221775382) (lf 122608365592731) (lf 122608365592731)) (lf 132505178595529) (lf 3440961) (lf 1080959576402952238))) (node (node (node (lf 1105927) (lf 8456732758) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1153043561135718432) (lf 26941189316623) (lf 26941189316623)) (lf 13282160193960214593576) (lf 9060433964)) (node (node (lf 9731956877) (lf 1153006176531857422) (lf 9731956877) (lf 9731956877)) (node (lf 1414197357163462698) (lf 8191237175415384080440) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 9445818464107210014896) (lf 9060434006)) (node (node (lf 12550660251) (lf 891817189756682260) (lf 12550660251) (lf 12550660251)) (lf 15638077641) (lf 3326229) (lf 98961147199532)) (node (node (lf 88521290481808) (lf 8191075029336124031002) (lf 88521290481808) (lf 88521290481808)) (lf 52232641372183) (lf 3178841) (lf 98964502954036))) (node (node (node (lf 1646727) (lf 7969660049559096819724) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 1153049058962374692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1958125) (lf 837768495797583924)) (node (node (lf 84672462880915) (lf 8560117990604973473806) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819218590) (lf 999913479102775376) (lf 12819218590) (lf 12819218590)) (lf 2105529) (lf 125353251881060)) (node (node (lf 1548449) (lf 6493947550754970746902) (lf 1548449) (lf 1548449)) (lf 52232238784583) (lf 3162407) (lf 113254932774956)) (node (node (lf 1026913085091496068) (lf 1153029267081691162) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8523604059) (lf 3457381) (lf 8322236470))) (node (node (node (lf 11476787339) (lf 1153009474932572172) (lf 11476787339) (lf 11476787339)) (node (lf 131953275027600) (lf 8191246172719034187814) (lf 131953275027600) (lf 131953275027600)) (lf 16175177957) (lf 131950321729590)) (node (node (lf 84023517438318590189256710) (lf 1153049057485979662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15369543875) (lf 140752388079710) (lf 15369543875) (lf 15369543875)) (lf 208915598884972) (lf 86869740453918)) (node (node (lf 52228882882575) (lf 8191093041535610290198) (lf 52228882882575) (lf 52228882882575)) (lf 8781650092566125297862) (lf 3375413) (lf 125352647884844)) (node (node (lf 3288670247) (lf 7674638256163890004000) (lf 3288670247) (lf 3288670247)) (lf 69825364418591) (lf 3219847) (lf 1080966172667232314))))) (node (node (node (node (node (lf 286727) (lf 1080966173472718906) (lf 286727) (lf 286727)) (node (lf 7046766629) (lf 8191183119025716002848) (lf 7046766629) (lf 7046766629)) (lf 6376071249) (lf 3473789)) (node (node (lf 79174300680324) (lf 8191183108030599725068) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 8560262118987189125158) (lf 3959873587) (lf 3959873587)) (lf 7449927727) (lf 102263641702458)) (node (node (lf 86871620378758) (lf 8559964871516177481748) (lf 86871620378758) (lf 86871620378758)) (node (lf 98530627489893313900199942) (lf 8191291226307494019142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1720444884832075870) (lf 810734802801426462)) (node (node (lf 122606352326811) (lf 846773497035620374) (lf 122606352326811) (lf 122606352326811)) (lf 8781650092016033906830) (lf 3473719) (lf 95663283601454))) (node (node (node (lf 1597587) (lf 113258154115150) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1153029267484344352) (lf 3154485291) (lf 3154485291)) (lf 130307766132901) (lf 86870345105438)) (node (node (lf 1187857) (lf 1153002877996924942) (lf 1187857) (lf 1187857)) (node (lf 1396146674501828646) (lf 1153043562209460272) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 141303419363537) (lf 8456339463)) (node (node (lf 10805780629) (lf 7674638249566820237332) (lf 10805780629) (lf 10805780629)) (lf 5973352521) (lf 3260685) (lf 86869875048478)) (node (node (lf 7010483411371519295630) (lf 8191291199919214952470) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 131955422773392) (lf 3260741) (lf 98961818484788))) (node (node (node (lf 1171591) (lf 8456732762) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 8191183121224739258404) (lf 105015240155303) (lf 105015240155303)) (lf 16175145161) (lf 9060712492)) (node (node (lf 11879456909) (lf 7305631307199385174030) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559963) (lf 107764891746372) (lf 105016045559963) (lf 105016045559963)) (lf 958563) (lf 8926511190)) (node (node (lf 1319067) (lf 1153029266679037972) (lf 1319067) (lf 1319067)) (lf 6107553867) (lf 3293463) (lf 98964502642732)) (node (node (lf 11476983971) (lf 846773497304055834) (lf 11476983971) (lf 11476983971)) (lf 1549287205854838808) (lf 3391835) (lf 6845726774))) (node (node (node (lf 1646745) (lf 855766401967898636) (lf 1646745) (lf 1646745)) (node (lf 62125695688749) (lf 1153018272770555942) (lf 62125695688749) (lf 62125695688749)) (lf 1663147) (lf 1080962875676033076)) (node (node (lf 1243022086067363844) (lf 140750105985038) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1597507) (lf 1044957171957956702) (lf 1597507) (lf 1597507)) (lf 17248886969) (lf 131950321729638)) (node (node (lf 846764701211852940) (lf 1153006177068728342) (lf 846764701211852940) (lf 846764701211852940)) (lf 122609573945547) (lf 3391789) (lf 8322121772)) (node (node (lf 56628540203047) (lf 6125057710773940551712) (lf 56628540203047) (lf 56628540203047)) (lf 8523604047) (lf 3375473) (lf 131949717749814)))) (node (node (node (node (lf 548875) (lf 8322203724) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 972880884343177248) (lf 11342766245) (lf 11342766245)) (lf 193520355442768) (lf 3383707)) (node (node (lf 81605370723237347941498886) (lf 999902480765272076) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 104466222546992) (lf 31339638464533) (lf 31339638464533)) (lf 16175194319) (lf 102263642095674)) (node (node (lf 3825410071) (lf 1153006176934510612) (lf 3825410071) (lf 3825410071)) (node (lf 927851487757353094) (lf 1153040265150922822) (lf 927851487757353094) (lf 927851487757353094)) (lf 3416479) (lf 837756397881344030)) (node (node (lf 105014166282383) (lf 104466222333974) (lf 105014166282383) (lf 105014166282383)) (lf 7583965263) (lf 3391803) (lf 95663552118830))) (node (node (node (lf 172037) (lf 8322236502) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 7969930276531855818784) (lf 12550791339) (lf 12550791339)) (lf 129757943210148) (lf 102263641554988)) (node (node (lf 5435957263) (lf 7305586271203111387150) (lf 5435957263) (lf 5435957263)) (node (lf 3825655849) (lf 972880885953790008) (lf 3825655849) (lf 3825655849)) (lf 141303419347153) (lf 1026933973798649934)) (node (node (lf 14563942553) (lf 1153022669609173012) (lf 14563942553) (lf 14563942553)) (lf 14027399367) (lf 3244303) (lf 86869875146782)) (node (node (lf 1318945) (lf 8560289131788860375062) (lf 1318945) (lf 1318945)) (lf 1777861) (lf 3342663) (lf 98964502839348))) (node (node (node (lf 204807) (lf 17181409403) (lf 204807) (lf 204807)) (node (lf 131403519221903) (lf 999902482375884836) (lf 131403519221903) (lf 131403519221903)) (lf 893003) (lf 837765197262700590)) (node (node (lf 14027202705) (lf 8560009904213916385294) (lf 14027202705) (lf 14027202705)) (node (lf 103366643761306) (lf 127556101046376) (lf 103366643761306) (lf 103366643761306)) (lf 679987) (lf 9060532314)) (node (node (lf 12684845197) (lf 1153035863748902932) (lf 12684845197) (lf 12684845197)) (lf 13893197963) (lf 3277083) (lf 125351036895276)) (node (node (lf 88253503491431971867082756) (lf 1153022670011826202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12765696389844703002650) (lf 3539291) (lf 113258019799094))) (node (node (node (lf 1006739467) (lf 1153006176397639692) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 972880884745830438) (lf 7583703085) (lf 7583703085)) (lf 7584194637) (lf 102263641554998)) (node (node (lf 1253525) (lf 1153029266276384782) (lf 1253525) (lf 1253525)) (node (lf 13624729795) (lf 999907981678854214) (lf 13624729795) (lf 13624729795)) (lf 1024123) (lf 131950321827952)) (node (node (lf 52229017165851) (lf 846764700942467094) (lf 52229017165851) (lf 52229017165851)) (lf 122609573945487) (lf 3408175) (lf 8322203692)) (node (node (lf 783718705347707014) (lf 1153011675298037792) (lf 783718705347707014) (lf 783718705347707014)) (lf 69825364451415) (lf 3506545) (lf 102262903504954)))) (node (node (node (node (lf 1138823) (lf 8456454220) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 936853186835775520) (lf 11879653541) (lf 11879653541)) (lf 827491) (lf 3506559)) (node (node (lf 113811198713999) (lf 140750240186380) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447573) (lf 140750240481328) (lf 103916265447573) (lf 103916265447573)) (lf 62129454063665) (lf 125353386082380)) (node (node (lf 5972893717) (lf 7969714097152671875092) (lf 5972893717) (lf 5972893717)) (node (lf 1646665) (lf 1153040265822011472) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 86869740716062)) (node (node (lf 122606218076311) (lf 1044938477710147606) (lf 122606218076311) (lf 122606218076311)) (lf 5436448785) (lf 3350935) (lf 1080959575597465646))) (node (node (node (lf 1220741) (lf 8456552534) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292772) (lf 8560262115688654241824) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 13208364209366475784230) (lf 113258757996588)) (node (node (lf 3288604689) (lf 5903651735997144842254) (lf 3288604689) (lf 3288604689)) (node (lf 12416622745) (lf 999903583229689912) (lf 12416622745) (lf 12416622745)) (lf 132506789224625) (lf 113258758373454)) (node (node (lf 50031738707987) (lf 999902481302142996) (lf 50031738707987) (lf 50031738707987)) (lf 14564270277) (lf 3227925) (lf 95663551791148)) (node (node (lf 270353) (lf 846764701210902554) (lf 270353) (lf 270353)) (lf 52232775721031) (lf 3244369) (lf 98964502921268))) (node (node (node (lf 1187975) (lf 5903624713299868942348) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 1153035864822644772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 811083) (lf 95666572329006)) (node (node (lf 1812127763) (lf 1153012773601722382) (lf 1812127763) (lf 1812127763)) (node (lf 105015911243935) (lf 972886383780364358) (lf 105015911243935) (lf 105015911243935)) (lf 7852564533) (lf 9060712538)) (node (node (lf 1319061) (lf 1153043560330412052) (lf 1319061) (lf 1319061)) (lf 44535388872717) (lf 3178789) (lf 1026922976333217836)) (node (node (lf 125906229436579) (lf 999903581216423962) (lf 125906229436579) (lf 125906229436579)) (lf 1826911) (lf 3490145) (lf 125351037190198))) (node (node (node (lf 11476770955) (lf 7674566187574735667212) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849681) (lf 999903582021730342) (lf 132503030849681) (lf 132503030849681)) (lf 8389501005) (lf 9060433974)) (node (node (lf 30238650327059) (lf 1153035863346249742) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926681079912863791333380) (lf 140751448555600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1711436586065756268) (lf 9060728956)) (node (node (lf 17044242358287) (lf 8191075027137100775446) (lf 17044242358287) (lf 17044242358287)) (lf 131406606491847) (lf 3211569) (lf 131948912263212)) (node (node (lf 95668720124038) (lf 1153012774809681952) (lf 95668720124038) (lf 95668720124038)) (lf 69825364451359) (lf 3252619) (lf 102262903586874)))) (node (node (node (node (lf 1204363) (lf 113255738163278) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 7305793446681575456800) (lf 15637815465) (lf 15637815465)) (lf 107598678076773038304280644) (lf 86870478995486)) (node (node (lf 7600770206283894702214) (lf 1153040261258608652) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101167217803412) (lf 1153035865627951152) (lf 101167217803412) (lf 101167217803412)) (lf 13577312605488242360368) (lf 8926494796)) (node (node (lf 10268893333) (lf 1153011674492731412) (lf 10268893333) (lf 10268893333)) (node (lf 7047028807) (lf 1153049062854688862) (lf 7047028807) (lf 7047028807)) (lf 3293449) (lf 86867459096606)) (node (node (lf 105014031999119) (lf 140750240268310) (lf 105014031999119) (lf 105014031999119)) (lf 132505178595473) (lf 3473729) (lf 1080959576537169966))) (node (node (node (lf 122887) (lf 125352647884890) (lf 122887) (lf 122887)) (node (lf 11142328842871013457958) (lf 1153049058693939232) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 16175145189) (lf 125353251864620)) (node (node (lf 10805715087) (lf 6125039686479826386958) (lf 10805715087) (lf 10805715087)) (node (lf 1414197357163462682) (lf 1153030368606601272) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 8892402629997261095088) (lf 131950321729622)) (node (node (lf 12550627475) (lf 936853186030469140) (lf 12550627475) (lf 12550627475)) (lf 15638143177) (lf 3162391) (lf 98961818288172)) (node (node (lf 1335331) (lf 8560009910810986151962) (lf 1335331) (lf 1335331)) (lf 12617996333166656897094) (lf 3211609) (lf 1080962874937835572))) (node (node (node (lf 1253521) (lf 8559955859918876213260) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715618958) (lf 6789194543922755797030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1941707) (lf 98965106933812)) (node (node (lf 10182836929063844724740) (lf 1153022669206519822) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825606689) (lf 140751448539216) (lf 3825606689) (lf 3825606689)) (lf 1908953) (lf 1080989263820882020)) (node (node (lf 12684796045) (lf 846761402407534614) (lf 12684796045) (lf 12684796045)) (lf 44535523106831) (lf 3227943) (lf 5771984940)) (node (node (lf 1026919682362613892) (lf 1153035864151556122) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 6376087583) (lf 3424615) (lf 8456454198))) (node (node (node (lf 13624270987) (lf 8560036924712169029644) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 1153030367398641702) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7584211047) (lf 131950455947318)) (node (node (lf 84023517546404981246148614) (lf 5903633724897170210836) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15369576645) (lf 140753059168360) (lf 15369576645) (lf 15369576645)) (lf 1711436586065756268) (lf 86869874671646)) (node (node (lf 10551960966121102983190) (lf 7305658333195195957270) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 8191291231262545068174) (lf 3424565) (lf 125352782102572)) (node (node (lf 3825541159) (lf 8191147090228696973344) (lf 3825541159) (lf 3825541159)) (lf 1827022) (lf 3375485) (lf 102262903619642))))))
set_option maxRecDepth 524288 in
private def p17865 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169a293c5e50a4d14c62f285308b5b17942dc45a58bca16b2285c5f70a15168e2fb85a48abf17dc2af45438bee150a29bc5f70a6d160e2d185828adb168c2b645558b4615522a9c5d90aa5116e2f6845a8b5317b42f5457f8bf215fa2cbc5970b5116be2cb85ae8af717442f045618ba215ea2aec5d10ac1156e2e8855a8a9717f42a545218bf61572268c5f509a1147e2f984d080ab148402a45198a3e015228bc51900a9143628b805480271434009450b8a16004a15ec4f505790afe27a82be858713d416144fd89de13f21e8c4f307a10f5627983d4879b13cc1e643cf89e60f3a1e9c4f307a5108620b84208847105c21142ef809a0bba5b9c047171528be0268a2e96d7124c5b5427d809209f2512c48916e50c5602683149443083c5104313842a28920f8c04b03e107ce02581f283ef012c0fb4311809a0c42186c04d061907d6026831283bb012c0fa410980720772050c0470141029602380a4820b0124082410780920422051c049020d027e02380a2813b011c04e4087808e027a01ac035010d0406024810083b700e40ed41df8072077a180c03b06012cfe2778b3e861f011c1874bb188fa2ec25ecc2dd152d2f5e04e807d00fe11a206fc05501be14d428c49c5938a27dc0b688d68f3b23f40b689e48e731e74134826f0e711e763ce82650f012f5650a8adf081a2b925e9ca15156a0b7c5494365804e007c1a8430f81860da45e942ef86ca0bbc1874bd380fe027a5e8c0470096096a5e7c475039a08da5e6c3eb07ba1c925decac505be28f25b2c8ed047a29ea503c9eb12320a3c5034601891e111c1ce84ba8b2b16542d18bbc88331064300458d89de2d9228ac5150b192f2e269847309f313bc27c45818b0215ae2f6856a9793294449d828f15692f1e24784bc978b11cc26984f696532ca41714bc38a9204e227dc4ef09f52cde1158b3696cb13e4306cb650c192f061f78506977f13d411582bc977b18642814037806e00e416982a0976709945d94bbb85060ab41534bb988ca13025d4cba900a92ede122824b05a12ed65a585989767089c11f4bb1887e10b25d7c1b3147917762f685dc8a3717dc28d80548b6f16dc02a45db8bb617e43024bad8b7a14fe2fd853e905704b4415451d8a3a015229ac5fd0a692eae02a80831753148c28c4ba781a603f25d2c3d907b60f74411481f903e20c41f08826903f0f8c1f3881e97470aa430985858bf216122f8c5f90be21342295c5fb0a552e861148b508a4717f42914b9f825e20ae065806a8d9b0f7441546cb8d9a1b2c035451d8a3a03842f285388b6f146c2fb85b68ab317dc2ac4b9d818601aa5cdcb2905c12e66098806a972f16542d185ce972b032c0de45bb8bf216ea5c9c5a30b29090613282408c1b18345b64b69969617fa5a8c4f516d12cb627a8135165a0afc22c8b5097230eb41ec83cc971f033c1d580690501106630185d4860b10641824b8d8906141a5c5c0c1013d2e2627f8b82970f09941724b85867201aa2a4c5fb0a9128ce51980548b1717442c545158a2a15922f1c4810a0d116e2f1845a84b3124412c450589de1412287c50f0c012dc6279834508ee2dc2307c22f08d1171630785c4970713cc1e88b8188a6141a5bfc1b30825175e30086030b35171e07c899a89ff13bc30686110a2a143c2ff85c709fd144628885d684fb036c084427b84fa018413d4b7d89162db21a7c34f069a00aa27bc4f109ee15d4281c4f10906140a5bdc215041e10ba2e6c5110b992de623b83f309e22ddc27b85ff0a2a18342804b7787e60d1c24484f10992141c1d383cc8bcf180c2e343a7874e171a24dc60d0a2a179c137849a96eb177c3094b7387f2141a2d8c5ed0b6117a630086030bd12916106820714892dc6308850f0b8e183428a85ff09ee13241e64b6f89022db6278850296d7026c11782d704b915d65b2860c8a27144c2ba45df8bf2177a21bc22b047d0c16182843696d30a1c15e4b678b8a2d9630785fe8ae717b42b94103814a028c00f805f020528ce2f2851c945f0bac18741ef8096084412381ee940328bc4fc820d140128be104820b141128ae5158a37065228ba515c32b064e28ca512c33316c128860e181dc86e70dcc51283211465287e50f8a2b0632289250fc31f064a287a1b9c329064a288218ac37306290006007800105e9279e0fe820313cd2d860258b6096c7012c109806a96c307cc014831096bf0134199806a96bb125c51a4b5b85420ae25abc20f16ad2d6609681bc96af012c0e181f296ab012c10881f496a713bc2c685930a2a14442ff85cd09ff0f3c1e884c9089e13fa5a8c4cf07a5141e2788506969f0cf40354b4d89260e1a5a5c60f0b192d165a2840e874f143c30843a18742018c1d34ac7958e22341ab8ac896930e2c2094b35882e135c23a8b34968f0ab4171450189e2122428045a18a2616825a2cb270ba52d0e07c817e968313f422882bc967f135423c84f8967313c4282458f89e22ce428a85ff1662163c28786110a092cc615f84cb16612cf63088b3b8c06163a59cc4f10c1a141259bc28505792cd60e6842296670e2c2074b318582114427c4b2f89e217142e385150a1e17fc30884f7089a1402596c4f3026a0b02595c26509160b842818b298b322c9e307860c964b11e427e4b2381e60a7218ac2ef06292c8602f80650501) (ReplayFast.packedGroup 6 0x1c405a8ba91a3514a61ab85291a350ce619c8c788b7f0f1c63485be9a3b04bc05f81910379346e05a83570109346603880849a2f08840354d15825e02fc0de4d13825e06f2670c10b18d63382109c213057134460c08b249a1f061c0de4d0d80de02a40464d0b887e18a623e84bc8c4f18a4313806a9a1314dc0734015802a005c0354d078676341606683a285db0bb41804cd382e6334a681c11318e101e603b807908d132ee1078cba9a030d7c0464cff82ee08f40454cfd82ee311a28ec02f0a3933ee0cc807a99f30da41b8846886f70ab45cd8b6c86eb0dd41bd8468849f0914127846899ef065c5924cf5877603f2679c0c900f200d2678c0d5051e038a677c031022201041958c2e99db07ec0e081d299d70de45ef4c6d8216034c0bc8c6c99d30cb41bc8a2e969f033c5a74ce7849207c401080a099cb00cc1918a3299c701cc0454ce181a603ea66fc011039d337605e80750139336e0588cd980e2020a66bccd70a2d31d628d85170a4a14d463a4cd78a6a039a66ac53901c5334e08680fc99a30dbc62e43cf87b20eb41e74ccf96760af2666c3350601332e19a8cc981920eaa663c0c90745331619e84b7019e0ea25dacba1176a0b923f9c3e30fe52d860208b611169097622e846104b933061e385a50b812d8602188d7008a23cc66081f3004a2d840824cc3824a0412660c04511e601a40328311004e041265fc5a70b812d86033806516c132f610981f29977070c0ed4cb9911e293c11a8a90996f02fc03d4cb5896212a42344cb3875a0f52658c21903bd2cbe298854e89a30eb459744c5839a1342261c4c508ba130a657c4f916ce2caa656c123014532ae28784f899532e4c30c8b6c994f085c13c4b3787be2cda652cb6d08aa0af2268cc5305061342651c21b03bd306e60d8b2a99432ed41704c9f84de0b8224cc3950931327611482bc9937070c0f8449b8872126c5b64c99825e325e06681bc81d303a414e45218a4214322d7c0d301c5158e11982ce861702c4016811301ce14e42938a33000602120f5c43503d60c2c2d785628a4314fc29080fb03d205a411d809c99030cf41d584a38956128c2344385867232021bfc37f070931fe02280411345158628c856104e5165e2068b1c8aaf31fc2ab452985ea165c2944c95819e0eaa649c33303e914f62cb853c992312541d04c8f80d201841d44c8d9406322e0ae8a929913102c54f4c8780d209fa642c46d09aa13e2641c205006201040878a32990310941804c7f8a4207aa628c0bd18a131f60708c7b8a6e14ba63cc429060131de06980e098eb038c005808298e714940414c7181aa0382637c36b061931b62f28c6b8a8231a629a80e098cf156c29d4c5f80de317a632c5230a59318e0718c3701f9318602f83a2811f01bc0474c5f811a14b4291808498bb01d405e808698b72c9c5b64c5996da315e59e82bc98ab03cc14e82a104320422629c283055a0a425c2c03b1709314603a8034989f0b6404d82da989b0f743c745678ace0b82625c0d701f5312605680ab13f9311e039808c918302e405788c0988b094c16e4c438a3215ec21e4c41865a17e2366c6cd10652fee1678bfb059530fe0f9825a987b04840514c3b817e027a61cc0e3186f14d42a045678ace166a61ac28f10e930ce2e88776986308bc60c4c2f840e28ca616c5270a7130a65198c28975b2eb41e34c2b81f20aa2614c5c1078d309e23b84fc85530ab414182a8984b04d42f94c2388b20b0a610c48b0a0d307e0e6829097fb0b4c5fe8c16983b11dc60dc5cd0c1213f260cc2d30591305e16982ca982b13245ed4c1389f215d459c445788ae0f32608c2d102a60b22607c1e7047d17ee24685fa8b7703cc1da43c197ba16ec1e04c0d89aa13ea605c287057d302609280a289a3160c2684c0784260772602c26505c1300e02f83aa980304840804bff858e0b6a5fec2cf17f708bc16e45b78b6e0e6a5f4c0ef17d12fe603e80a497ef0b6c57e4bf588f213e2597cb2f079a113c22984f917e715d42834b81964e2e041e64bf18b9a0f3a5c8cb910c1128b651a8a2d06be23425f7c12905712fb62f383cc80ab0bd42cb805497d708bc130451f8b9a147a03dc07b01392fa606c810097cf036c5f2c12302012f8e16982ce8b93087415c422d84ba097c11681f2877f0efc2ddc5bb0b912f8603d80a4977b2ef45534b7380f62dca5efc07b010d2f761a285d897b711dc27c4bd788ee2e2c5b384f8974f030c04f4b918a22103a5c5c3ad16830d141e64b3783661042598c21703bd2cae1a383cc964b036c080482b868a0f42301c47709ed17f6060809e8bf7089c22d437f88c60dfa2fcc2eb062117de2778b408beb011c5eb45f389de2cc22f6c4f1165517ae1f9850089eb13d459b45e580822e9a2f0c21d105517662798b908ba313bc59241038092040a2dcc0c705010b0627a82c0883f105c20f41d1806207420e9c03103a5073e01881ce85ef00cc17b42f580660bd217cc03305f1020e0168082810b00b404240ff808203fa07ec04101f903ee02080fa81c700bc071408b807e022a047c03f011d023601f808c812300fc04841eb808607aa0f6c04303d907a602181e881cf00bc07342fb80660bea072c02f01c9038601780e0861301141844307808a0c1a185c0450615159e30185668027179400945a78bca)) (q (ReplayFast.packedGroup 6 0xc7469c441f89a611cc20f4d11824234426eecc650105376e03880b301053766037808299f7092c67d4dd78a6a340a071c0d501c537560c481bc9ba712e413d40e38226038a0f4c1ff054a07a26e8c4d709aa1df26e7c4d31acd373603380690571372e19b830088470674130429789a6108a094c129052d196634286ed03ce19626e4c21d1abd371e0c78b589b8b08540f84d918636147220fcd91083d370e0a382ce9b830f644204dbf81e60a7a6dec46108ca12f25cec33b1739296e52d8aa7046a22826ddc9ef10fa08d45014a57953e295c11a889c9a7b117469e43d187be0f4214bc297057136e6223844900d5365647b83631615363658c8b1106be23ea60ac3db071636545a0c5e70a1e30545a04367891e117c1b384ba98b70cc419d837c945328ec21a8a28942f0cc4661802706191ad61f183dd1059090611382408d671ad4359802a8a2b101c50b44f589ea14545e7445583662d1a1eac16d11d10b0e1f783ad1b1a0f54161861108aa141a2edc0c104fd108e2ed84228b1b08a42c68b6d0996315a5c3c21b021116662458b8718b616625c1c99902e2239a242c5c5164e2e0a182c485060936de2b18c549b0b133c26482bd88a2361415e84f895e704f45f1450b88162bca027c5370a16013c0714475882e11d2413c4bb104e12f26b9c0c1049235ca694c1831a512e06247837c8bf717145c0447588ea17ea6dac13317f936ce28187589b63019c0de4c3981a6042c61c4d798a222dfa612cd7917e92f0e3048c2496932f0c2994489868e12221f4c1b307d22d226d7c157076936b65b88b389a2f032c1404805985a31da3fdc33d1a2d1fd647d81711361122624482a68fdb0f8c2f14759900a1fb42ff87588fdb1fb43fa85c517ba1fea3acc5d10eb136ae1ee83d1074f0e9c59c408b80de022a06fc11701aa037a5e0c13d178136a62038aac8a3f13cc5ee83ad0a3d369e009854f0271369607982a09b470aac6d0c2d31645367e1d683ed1655108621085db8bb62f2a1fdc323064e0fea6cec0d30a39359e6b38ba083a707ec0e94cff815a33fa268c3dd09a1148602185209b37044c28e4d9986760e8a6cbc1c703ed0d0e1c583429b2b17542074c6381a6318a6c9cc77127536462ed84f898470bac18043d59676179c1ea449d891e0e02237c39508de12721eacc2307a9361e2498d869b1f0cac28d4d8d972618642c985cd075a0fbc283845307a9362e248825a9b13119c12d455787ba2d020e9c1c10aae074a6c3c09b04b52cce1f38b32823f047c0824d8588a216326a9c4811aa532a60248047034d17c61148ca888af18142ff85f10b8a115a116c257042a08b26c1c1230209360619e83a298b3122c1158c589aff0f5c59c442d88fa10b2652cb2716963292673c21119cd35f6219806a9af702fc0434d35815a34d2607c22704ca303a6bcc5d7180935de04d82568c1b122c3064567979e09942b3460f8922183a6bac4790b1935ce1088278990f018c6434d7195d2239c0be8998886700ec01c84329adf06cc1714d6d98a2059a2c1c5830c1535ae24882dc9ad304f460b42f7883a0bda22cc2ad08b1359e5b48bf4993f01a40f8445997ea175c64f42c187a611641604d6585be284a650cca11aa930c616b8c309ac7117c25f4d5d80ca017c13c49b5818e00d24b5c9ff136a05e44b548c3843a09e2455c8c312de05f4508479f8f3e26540ba88aa8f3f05cc0b888e28f070b5c6ae473b8f3e1cec3c14d61842e2fb23cfc26f04ca1e7a6afc0cf05011cee134873a97db03041404bc1845e0b5c168458787ee2ce2153cbc1075a0fbc5f68610847f0a9c11f85730b0d357611782c89ab72c9c5a58b6d08aa2d42210c47309a610826acc5630211355e240826f06f52f3e1328227179d0af62ff8455057915d659f8575184135561428c9c9aa711b42c645bf822e16fa60dc3db183507ae18f81ea997f0c7465f4b9781ae2e5a67fc07319fd34ae1fe8d2a8fe70f743f94b4387fa2d0a678c11519e134060578d0099eb044467a4ce78182339a6a8c11301c1317e0548c5e9a9f0fac59c4d47818e351a675c19b19d531be1978c6e811f02a40474c49815e3122460c0bb1181179608585e4993708742dc420f841e326a5b0c03f16c10bbe19782ee945f0cb45174a21807228826a6c49301360982654cca916a1352e65084f49a9306ec0dc806a857b2d2c15e4451889a114462c4b99843a2e626a3c2170501351610b81da997f044417483bb05f232fc1e34d43865e0dac0fa4d4181860dbc0cd8bde9a7f123c25f8d3d88be0e0a69dc493070134e608e851a8b4700cc2d1851b00120bd203dc0c100f534de2328467070d34d611e8ce29a6705b46714d3181860282697c0c900692d3e10f8b4e9a5b00a40844827819e0e8a38ec36f0bd3030c1d143fb88ee0d141ac424f849e03042fa434386860d621fac5e909390fc6390871d07da1c9a12fc25f10460fd4418425f87f60fc4413425784be119412b4d2b9686155430c85069a5302fc5ef4ce181a6338263bc10b18ed349e23e842e98d3019403081bc8b5731a42d54d2580de02a40424d2380660c845194d2185d20c6417a4d0180e634025cbc071005a02e4086816b0082143428b840b0a7e152429180fb01fa04ec09c8cdb010a0eb45d08b97168133460d08cd09a3f0de40c88c5c98f3) (ReplayFast.packedGroup 6 0x1b86402808289df045428e44cd80c20ae21aecd8d06c20d7447944c790aa0d7c44d445b8dc22a4a1a3c479044e13bc1a3848d098e116c2e58607165613245fa44c7899a131c6574d2d866a0eaa1dfc3ad077e367a684c4d50c050b0e09a82c28d2b04b40668694806f011c01b4c75838a076a214c02f18e90ce62148d2d0671334e2148a209987034c6694cb787762b0606985be8b2b05b42ca4887910e0d5c560476d996e0f741f1876c996f1dec1ec877098ff10344ef48018ff20f644004b89818201aa58bc94f123610344a949e58852328a3dac3dd07c61ed24d3c7bd07b21eda2cbc5971631254620e87428e4f092453a47219396277c24b89e484bb026c12e471f8e3e0fac1f283df10611c7e38f872707b21c8238fc3e307ba1c7a40fc8f7011622723bfc40b08122c5a38dc0d501a625821f8c71b07e11df65d2881e8e370f9c1ee83eb0e351dce08a811d12a11d5e20e832518850946128830f08d11d3e22784c907991d0e3b9877d0efe269c2e683dd0e9e1d5c5c4813318fe1d0c65b8be298ff1dfc36c861109aa31fa3a7ccc30e9d33ce0e88c6718ed330e3be84510efd32de169823318a9327e052809f004201840f84c7f8a1e13ea20cc413083213f2639c05f05710a6e0e582ab05352e7e49b828f149d11461438d5b08a22e7a617c3451b55300e0338c02984705940ae887d144e0d5c51a4c1f8436088414f4c1d873e09dc04b845d0981306e3f48ba10f092fc64238817100211dc27e85ff16961f7c5d0877a97d7120c2fb4b9f8bfe13f2417c3e307ba20ba027c5cd134d001e11a8cda800b002400380050006013c6394b9d815233625ccc02d016628ca5bac0b51a312ca65948b3896c7035c0bb813a96bf269c1ee8bf0969f06345f449b583262e524d7c1ab189e06a24d5c32f06da17a215fc4cf057d269e30b86d8934734340378ddc80f301e401a49a1867a0eaa4c0c43f09750e9619a83a492fb086415c45f796da184459d850f09f6132c2fb49779b1234ea4a6c1231233062c0514037806e2e7242bc0371b711fee01b8d488fdb00dc5cc46f5806e2d3a377c037173d178601b85e0869f00dc1a746e7806e2d8a371c03716bd00ae01b802a80d700dc035430583ce0c12370c893046a2942182c30516ea2892027c02f009d1b4602286d08dbb011469c46d587ba36b2321c0450c8516be05f8dc68b47042c2d74557863237a2279c3310aad115e0558d32811702a404541dd808207720c1c183196d07ae279845680ab08040f5400f86ae168c29280850006003c02a46d18172379a03bc0c9136a33cc1408077196919f61ab867c8d8f287457e817511d9117622e845f07011b0e4d1835f134d1afe02c805703791a7e03980ab02de14cc2958549188e1a6e1ed813a8d2b00dc3fd4643863e190a2d2c16b01f914c629885a5011a003c183468d85d20c6417c46818136124c16b8bea8cfb02c468c4679805e00b442b4675943a0b7c55d467186460bd2330c19517cd190e0188c2e8c7f044407e43d38b262e4c2e6860b07a618e622784fc8c6311f421f842e8aaf330c013831080ab00cc1ab832100a913de26b8c1e8933079c18244719a121492219c3e30a0d00ee48c894d081a254201cc3dd074e155a01bc69f006e00ec34a80390cf21a0433a8431176210e4338867d086612043f686150b52126201bc69f08e218fc318863909ee198434a80370d1a356c31dc5ff0ba113de34a847909aa13dc36e46398d2a00ec5d886bf0d361b9c241869d0da118c601d86e317621bba238c6310d2a11c45b786110937143c2e8447188e2120401c803b0dc6126c21846318d2a120431c86310d3a18ea31fc03b0c7e2ec432146bb8082367234fc6c70d7618445e586d50d86179c5ee869e8d771a5437083e307ba1aea370cb390d291b1e36386bb0d2a1b7e2ff8b270db30f7459c46c78d2a17fc59386a587c62ce234ec345054d1a5635286d90dea1b1c320cc1d17b910ce235847308da10cc36f4633875a306a2edc46d09f916560bd817712ed12b646681791151112e1ab8d24888301bc0548ddd011510962ca8d5486eb012c023846708c6098210ac47d088235f20eec1dd18fe085423e8ded06ea269c021898103ba085423e8a2112fa37cc43483570c661a5411a841d131612b44d74375808626040ee821508fa28844be8df310d231fc19784b10956308c4c589af134208d420e8640842b00fc4588c7f06ea08544d78c9f0d3908562258df310d237c40ee803f1162010c4c08215084a109c4d0897d06ae18cc11a85db13151a766f988690d3a0d5c4d083af135610344ca815d12ed112e6f988690086260463f8a21089625f44d78c9f0dc21a7420e8def18462682225c2150666112a6f9c03f18a222c26f7c32f065a269c1ab89a09bdb26846f5c32d18450dd64d380c31bd5077601f88b1008626046f7837500c2010c0ee8980993f37b424b898a86eb31fc02189811be200fc4588c9f1b2e0dd264fc0a10046008464f830c9be300fc4588043130237be129899a9bdb12540218981007e22c412482110bb537ae197836d07490b0e14382c29bd30ba41834c2d985a34626f3c31b1465379618f8a3299f7030467d4de381aa14725c2c221170934060b68d009bc306941be4c638216318a6efc1210302325a6cec10b1b392d660668b589a73))) (q (q (ReplayFast.packedGroup 6 0x39c08b8988914b085c10e82a2910331dc0738115130921de29985390a56149c686838d871a3492429c853016202e4440485390e602d44fe485190a621dc05a80af10a121de43b80a91191214e05880b90156214a451c9c111a205dc4bd489991b622144c680ab00de05c4046835b0741224647b81711351222e62488c111b119e610b821d053d190e07986791645128607386430a71127e250844d093d125e1ff877d1115001e24b84e1000d222e588895713622c7458c831b196d125e00384df092d19863b4877b17ae1dc224bc00701e609c61da829f183e0ce2008c1131209001e13180f3051a0044003866111121c84138888b092e253c44e80d50166039429c85271122336414a8a5691170a3445189590166035407285390a4e336411a8a5d052a2baa42fc31b16191a365ab82a08cf308641504661800e125428481531122054c24a850915d509c6003888902ca2244575400784e20574003443181ce168c08b89ac800f222c079801104e21a34274800712360a54131828d10be28fc10588d113de21f46dd80ad00de020c29285370ab2337c0724007892a1a3419d800701860eaa003c431051a044c07385390a4e00bc44580b7002209c4648868d09d20a540a983af114a082c5b08a33064a277444c800714a910c64458431002209c4648868d026213a41ad829501e6198405b8909123e229c430817100de08d433c488b82ca09c2218c0b7002209c4648868d09d20d6c14a80f3051a222c42f8431005e044c07385330a7214ac0a983af114a082c5b08a33064a23bc44c89dd115305b468648a58226039c299852b016e0d6c452485f8262198615a8036886302dc1ad866110be0ebc2188947123e22cc43046618cc22512445c04902620cec064887b856a01aa346c68d0186029c24a827102ca004414a828d111600bc45481530a1221ec1058b61138228e419580de90f726fc4f6887b119e035411a89a7173922a6445802f0d1a030c053849504e20594648835b00220a54146811301ce14e429381530a1222a41058b6114660cac44f8a59000e2782454c28d0226039c299852b114b1e74134809111f9222e00880f31116137448d488b8d1a030c053849501e609c40b28c9106b6004414a815310be1424105890f10c2254c48f8b61005a001c08d832b1751217e486885f123a2294003816d18ca311a346c68d10eb03cc48c468d892a0eaa33ccddd1a1903fe06980fe84e303cc24a8159092a0044079828d10ea059c138833b075e0eac05380c309d2222c49d86791426082c4bd868d144d19e6017811315d6039c105853916c228cc1928ad484e321d424a80f3051a222413888cb0b7634b405380c3120e19e448d88a91241241e05b893b005e044c073853915d6082c5b08a3306562b92465c88901e621d40b38011111719845684271911203cc43a849507420a341b7836b1116232c33c891b142609c445448cb816e24ec017811301ce14e4575820b16c22254519832b161d222e079888b02cd22a61058907119622a419586ba920f082c01f89070656283a370c06f0dc1248651d8a3712f2233c1dc817d18c5246619a83b4920f2414073853914662e640568850920b045c085897491cb043408d890491bb0cac18f89489117300c67b4875892a21fa138c0ad11a1099e13782690c55004629d82710022125c24a82670a122b0a133c2710022082c079828d092a21fc1d0887506b62c8c0a98889141624bc44589cf022600bc07185330a7214ac293889519b62afc13389ab011e237a459c41d046a1d0a44ac0451bc921d605b80b310e909c629d82709123125c56f427185be004424a82710a122d72138c271022a0a3407385390a4e0b7c24a887f1646054c444887d138202cc1378cd891131254284487f81e60602346c3250d75162e0618d2c8abf036c082427185be03cc138853b82ba2c8a0acc0cd02b109c624a850912350616129820e82b30eac6968158802303cc1468011030a09c4504892d0226039c29c852704de054c4e68ddb02ca2222138c011092a0b7c2848a3e830b2acc0088d6483033324665815986760ed2008c15d02b2004407982a3041e056c0c08253127231dc29c852704de09c44488dd911c906060798147128631dc29c852704de22546ed89d882b305744cb812101d20412008cda101e60604008892d14d631dc299852b15720b6c0c2818f139a33fc46e40118302098c346828d021e004463b853b0b1609bc138815905670a94159415994e605640a2887f138601c4370401183023684079892104de09c44a1893902b2051442f890d00e2020c29285430abe0a9408782db05b205a411d80fb002207a20c0c0f30302241c09089191285060614689f3051a045407385330a5636840c08983133a22cc16d41818302062c16d4181824229e40c080a291d7048405f8dd4916705a40c2818f12ca34d4459418182d206240c088eb1a6a27624f9c26f04e22acc0ac81451112273466c80d5134f149429b80e48f6b1ed44d349bd8bca30dc63b48b7864231e2294c32105d214a208fc0d9023d021605a850d0a3614ac2928d0d0716021244dc045008627ca346c68d1136082c0fe8a6a91371a3452f820115151a360ff820d0412299229ec53d0d191656124821103e112b644d85950959226e45b895b02fa26f2402c18f1875) (ReplayFast.packedGroup 6 0x14c62f285310a89169606b85a48d8f1b1c3ce87f48f3f1e7c455425f87d6097a002c0b1000921962488c1c8b4b04342d240ff821603fa111c11311c9071e0e381c5044521860ca86758cea2a5a42ec07316c5216e05a8c2c90b30bb46f58b4c87330e6455b46cd8d9a0f8c6e0485590aa02e405b8a9c90ab27fc05d8a3090a702e405588f490a3085c14e81de903f21ac432817910f1165e2cb89c112f605e451e45978b2e05ac0b789b08f3b05d40b988b486bb0d746ca8d8c8eff02bc05d88da8e430c7c5cc46c792f628f40be88d08d1b09442fa467d82a62f4a2f7c113023224ba2dcc2bb0271165e4b3817313c505660ac896a8abf2e0c50a43819bd60bb41c0453b804a07ca272c8911469127e5548a67086a2a6a24bc2a5157511c646789bf02ee25e222ec2ad1a95112e12585fc8863228c21888bd02e2259a218c16d02d622d2211c12f1a1d05660ac817302d627220fac33103e90e6654a82df14350e5610f8bec85e30bc40154393824a157a1c6caad12660a3c525434d8226378a151cc8f1abd0a560178031005a2162007c00f0a3a1aec06a895a83030e0c1bf834d0621036e02080da82b325740b7898a81cf05ac0b989d681b70114021897e811f012c108806a800f30d44384001892a03cc003800101b6023c073888902b223ac14a40e7851a001c06d8001092a03cc047888902b20a8c0a3815b12562a7c44289cb116602d429c852701cd05660618d2d0769039e1ca8d18811f03cc24a818102b222240c0815b01b6000400380f3051a2a8c54f892b11b6221408b80e710ee023c0b4823b17b106061c68889092a0a8c1d0835b1806036c000800701e60a340c08aa31256236c442811701ce14cc2958d0d02d2028a1c6c889092a0a8c1d0835b01b6000400380f3051a0e3424a887f05450e36501892b11b62634442843102e214cc185c52b1a190a8e00380db0002222414acaa31406103454f40e991da28740b8899e81bf1dfc2cb40db81be087424a8d1701be087424a8bed01be12546e480db09c2037a06dc00101e60ed424a827b01d203cc06f82a3052a059c18580db1b050c2e07480f301be0a8c14a8167111200043468c41092e34ec249837f08ce108c20142a39112037c00080f3076a087424a828100c62c841518105004e3104180842f08ba1df41ff8b1d1632103451e42a3843a1254140806304f6310424b8d3b08ba10bc17640e981be087424a85b881bf125407980df02ba11c2072c02f19ad037e24a8b8f16460004444849501e603a4146815304f60a8c5f68d73049607e410f894501be2bdc1ca8399081a0c2c44f40df805e28d451c89f7138228ac072804301bd0a8e24a827b04760a3415189df146a23dc4a780e3067331ec22b42a38672246c453890f02da0a8a19ccb6110a2125413d823b051a00bc225811301ce14cc29c852b0a4e21541c68a3303f213b419c829e871b0c9c1c988f91a4a227a151c38d081a2172074c1651a8e0a8a072c0b5017221f2007c1150226042c4b6400189c61254000833b07560a340798007075e056464a80a7018614240078c030302127c0a980e9020a0394440892a81cb1254299852b01c9127e21c849506760eac0618c9507120f0c1468a0311b6127c4e585ef0a22103c49580d50d3e038a072c8991405003e5548a03151a2a644958b61041a044c019832519ad000629d84eb09ca14ec274800f028e056c1d7800701e60a3449588850e42035407285390a4e169c0008a9e8a7714ec00744e5801e0574079849508e3032c4528280848f011c5c4400f801e13ac00784e9048e0ebc00380f3051a11c454f892b1406044c07385390b4e149c442800195522a6419483570002346a238c92b02a2314439080d501ca14cc2958a9f11161c8450188db071e05b4623400f848e001c079800f09ca24ac1238007075e003c2728471051a1b1c08980e70a72149c59184e502a62a7c4e588850cfa2a62363c4e5140511c6003837382ca2a4a00ac0150069003e12383af000e03cc2388853001e0dcc0898889110a2aa454f8a8d0d8e2a621b9c9271252216c491879d1249003e42989fd13f60dcc4fc89111402003c439447182ca2c8a123c4e3048e2c8a225ca0b10fa28d44688115011e039a007c115001d0e361c7839518bd023e29985390a56149c1c6808e848f12544648bed0b7209ec0798153048e13a40a9823b075e03cc43084e902a60ebc146844b01aa039429985390a56149c42a88ca88972704225811308e1091e24a8bed0b7209ec11d83af048e139440f8861921e246c4a78861114e251c22b8c650cf9207e272823b051a207c08980e70a6614e4295852710ab112c22b88f711de19f442a444b93be21bc45e844b13b9207e272828d10fa282c5138a35138201c408a84711a35091e24a8281014e16e41d782471112246c4978959128e253c430879d82321b1e1068325001d091e24a8281014e2fb42dc827b04760a34444881f02d21e744e2824708061b1a3cecb61005e2364089879d01ce080429c8a3306520c9458048d986e621f45058a27146a04540ff800e919721f46118b751469207e40f89c101aa0394299852b19c6234240fc11301ce14cc29c852b0a4e207c1c7809111de215433e88bc919303cc33c44ad836612b2460c8c116360c7c58548c186520c6c58948b398ee)) (q (ReplayFast.packedGroup 6 0x280c10c8a430062018403480650dce299c02182211552221454b8895032a2a9c0d1819d034a26344e588db0a9e0ca4192831f0fd62a7a2a7c0b103f20184034850d172e14ac54f88a906b60e8a0caca8d1916280c1108aa908122a8c0ca832508b70ebc54c419582d207e4546806100d201943738a670086086452180311916280c44280b1152e225451985170a72153c291845b139606540a688b1931a1aec495445b910a01c466d845b02c624ac06a80e3194204e244aca03021a044c4c6811f125521f608d8d8e9023058c495480f841a2252103c0b10156221462888da830b081c1008a43030a299a406c31b06422a6c6748a9890170cd42f447eb95322a6c3e1c2eb18dd1e9e0868113131a2fa4495477f81a6320c1478cd486c31dfc1b0478784421b8a361c6c311611d9605880a911991d7e450887d0812227a11fc1e704ca089c11f408580de00b4042471591ae0a9445a458b870e162c1be4581979e160427b41d983b218c22cdc26f0ed209bc24a876700021cf464285ff164e1d920e8c8d91976085c6bb40f789aa0a0c15682e10b362fd45e584f9089a2db449c86130c3203dc2bf85850b42314c1498bbb168e080c0e081d118ce35422cdc6050bfe182c2c28b270b420aa459c8173168d0b8615684d506f60b842268cab0b350f9e1f3875f101e2034408871507d618e436c84ff1b6a1faa3afc81107ce1e9c3c3896f0ebe368c2f647a792da30c43f543e790220f9c4b687ea87cf203c3d3875f167e18142ff8585164e25cc38a87c316722eec5be83e703c21e1c340880a92e711e426a83eb182525be3f5878704561f0c5a88b930c322df4408496d8f861d7c4078ba112d72e4c30585d08537182c2d086070ad608dc14d82e092cf184c59c49659212096a4b1c33f08be316a4afc48f070524be57e8a1d02e6267a3b0c47908ee1d821dbc2d305390b0616083b7125d257613c8cb484ab2e9c12a82508ecb2dbc3b2495b88f211dc3b4495988c2119425d4957820e028c00f805f010d244617e8108921b11446d948f588fa12fa3d5c4d509a61eaa2edc48117e6176a477c4dd053921ae488816f02e6257a073c8ef11ea039c48643d587aa255c43589b892af05bc0ba88b887ab0f5450d436786ce0dfa314c629098523d60b788f4856702a44d1410f821e0aca2f1cb710bc5021601f8084916f00bc45b43f180620fc21dfc3ed077d0ace0ff82b28fdb0c7465b40c7819e0cec3f64015818e00524a8c1a31959253e2498976904b0d7c41243a186de0e821c2c47d070a33342614949841a07fc1028a408887110c4f04947865e331a24bca7b092e267a42fc329064e217a499c201112900ce0178033128d24960d18674923b2d9454b491992320e8a484c461177113062478d3d098123fe5738a4f15a632e44a8423d94da2a3c11e88e08447045447f401184460042480c9e713e207ec4f448ff821e24021b0c361188d00460088909022223fa1c6c38d123a101c49989249287250c55081fd150d250e100820b14c124e65d18b6c922724e44898117141d24e608d8113126924ce49a828f149924be57083bb132924b60308c729253045c4804927956224966d48aae9063121c418482d85b22bf20f5c3ad07b207aa412c31b0b6d208623e898087f318c442043b7876e0ef44c943f387f20fcc1f7882087f320941fc882c9063079c14182ad047d1e3e4188b7d0f1d248e2438c0e8be711e41e9c265044e08da15fcd8507a617cc5b382be85832b6456b83b913210afe15f82c0866710fc318833309d9248615685ec923f08446af425d95ca26641dc8ae8845b026c12e822c834f069c1b781aa84f308bc13c491d973e2ac2487c90f1421072611981c888bf117c23184ba85e30d3c178436786ce1272488c9b702f225ba477c8ef1435243e55882df1521243647a89b882db05b462f49098446004448b48f783fe082453344cd9b9a300c26683aa866708640ed40df81be0cca221cc7f1381037e06f88f68667037c51c421588860852127c30f096212a4127418183020ccc69f4181891e0602467ccbb119d23c6022803f11e123a647489d702ee266a314c48f0c523332483c111022e240a1eac3d513ad23be47780e781ce2582482c0cf096e268247bca3d080e28d247ac17912e123be0b5899a91cb21745978cfc913323a44cd817114352006176889886670ccc1bf47f38fe6200246cccbb18ea353244ccdeb1131233e63a825a91970c7c58248c9990e3252239c47908e5231e1d68b5e8b1b120c23c858c90f70adc43d475780ce31821f8c2070ead097e12f83f0917b082c51948bb819201e2268cb7709a1013e0278bdc9167030c6cc48ab894e22aa457c20b040607f452048ab895e11a2451cb11163e10d4544422d892208b425e4899891e0e1a441c0b70162220a448c33f0676130a445c047009a0dfa439c1b310e5220616b827a90ff09d413b806a8e9f13f43a784fa8f2b2df4281879490ef123c6b1837c8c7336141ee86d9074e18441e6850f0c7117ae5bb84fb0bfe2c9c2f54873855a2ca2438c6110db111ce2398742883b10740e9486f825e2e52236c48106f50fd623683f50bb51cbe5c884fc88ff120423f872e90d705ec462430985d20c6418447f58a56022a3cec79d118e25cc0bb89ba8f3b1e7445d817112c51e760b6816b115d) (ReplayFast.packedGroup 6 0x5c20f6c1e903c6061435c81ed09220b5c410864d0d0a1a446e786e483db061432c8047006201340258a7f06be2a0a0b8c047009a28b4018804909ca05c41af89a483d306140f186f7008e01341b3843f0d521b6c0f2c6e509a62f5c36441e3830a0134025804703c60dfc1ae82210d621844451850f087e1abc5e586b683c701340c2805900ae011c02d805d07fe0d9c21f81e5167218442f3850f03c62dc45e586ca83cb1a8434c8bc50d2d06160c283d703ca14240f48403033a086c1ff804d008e12741a0846704561b3c34981ed1a122f8c32f422b84560e9c1e6422b875a2ce45b883e684432e3428086b083d306140f2850903d2016402b81bd030e05741eb83ff009a011c24e8467059a088437686cf0c721d62110c1ed04371b6c35482078c821b220f6c483171a17dc3458b710d0d07a620183d7195204cc09e81e90dda163c3ac41e982660f5c0f486db0d222d4c605868483d3163c5c684ff0d1507960c283d70dee1bac5c686110bce078e36286a117ba1b5a0d0c3d90d5906160d081e303ca07a42688047009a01241f686c3075a06142e585cd0b6218245e586a908ee0e2c1a18c15197e2c1a0f4c6c903c607940d08b7907cd07960d086c509121bda0f1c1a1008e01341bf80490db61df435e86930d8628941c58617160e14441dd8b328343011c026837f0d6e1ae435686ab07c60eb42fd85ff0ba218da0ccc04d008e01243ce4089892a015c02d823b04d202220cac4770e5d06161ed8b2a82db09ec39d8002826b31440c7819902cd04ae5508409154904a6620858a824704d41ef8b53165a17345e1410f932a05ac508403180b600c446f88e7024604a446881b3025223440db810e8253057447341238252229a087c049116a0434017803111be0134479804b11ae012445a805900b60ae414685a318c614e41dd893311f213ac47e40ff8e72000a05ec41b0a7a0382018c04b009222d438a80bd01fe043c01888a6821f03cc07f804b00921c5432d40ff8036016c14680ff051e229c0b188e6817b012445a804d11e60eec47c80bd0762229a05ec0bd051a006c02d828f01ff076c46940bd8096012438a865b116a235c08785890a6a168c07988a68143064c35f408984fe000a018cc3901fd004e22f8b8080073234549800302a6272a001c20700622a8c1d880311546004c3d381b3125600bc06a8d030a6614e42a48003154e1a7c20588db153e011c061833b0bd20db454d8c51110a01c409d83d9043626f403581251319000e0d7892b01aa340c299852b0a7e152429c802f00622a8c0448a9f0142000c0388073110a236c05e8047101a05941a68ad117a607e4098818500d60cfc55440a180622a8c00987a70366028446d840106f22a6c368812302da30244c64123855e2a3454b818509d62aa2050c1b3002602341ad840081130f5c0188aa303660e2419d840f0e3a175446d85e7167601cc0468457027204ec59584cf177d00c65498165110a02c40a989cb006206cc00981631256103454f8d030a6614ac200835b06de311c46d403f86ee324a018c409154d004e6458a0300622a8c00988db081200fa018cc8b1406004c46d8031153e102c01fcaa7034a2a5a018cc8b0026236c0188037025604c454686751256004c46d81a5154e26ac00988db018600fc4c6803102d22a6c1de85e518c6151c146828f0aba290c65d81df03b631d453388f7004206fc15281ed03d2127c11d842719f2028201fc01311b6322c50181a1154e067c01886750812102c0918aa3006e2a7a009c0131396054c54940139916280c54b8013131a04cc04481a901ae0c6411d8073015605a41ff835b188e14b416c854b0b71004e54b801303462a9c6458a0307620dca009cc8b140624ac06a8013131a065434f8aa703462a5a009c92b01aa322c5018073015605a4110852f0a9a023409c80131bae1502009c3190456123464580d51406044c0178073015600fc0b485a502da0a1c22e80e30a72004c21b8ccf0add004e1ad81e303ca28cc009831706060b9c1868a9a8a37048c109445b8a5e14dc681437388122a8a18ccc8b1406115c18c816315250c6629782218a6e0656645845b140505b60868c4a806305b44e580310556051c33e416d832a00c4155806100d205a46458a03044222140b68aa706320dca22dcd0312550dce50188db08162a7c1d1835b1a1a14b45e981631bae24aa0b6c16d044222146458a03032a07e44d581a1153e26344068b9682db322c5018221110a00b40188119032a0aac5b088db02da153c492898c82db236c5b08a0317a6058c495837306b60dac0b68391153d0dce0fc806100d20e8c54f88b7145e2a62110cc8b04410c664d58c88832b0654646421b808a07e41b98a32832b05a4034806103f200c454d81951396116c442831911b602c4022851b1552086c5218373016200b408c81af055628cc5e9853919e2204228dc031035e0aac0fc831f17a619d40b1819f11610c66058802d0232146c18c8a9e8a370c6c0424319808a0e8c1ad8c470a5e146c36e831888b706bc110c031055605945e94195832a2a6c0a8822119190dce18e83198632116c5514221910a0dcc553819d04410dce4c68169077a08840cc88db06c634342978543198605344954221835e00c41558674832b00c41558c8b10c100c61b98a8d1916)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c01683090aae10d421d835b14ea30a467380a911cd03f618f802d0166082c61440a1819a0eac6288893005a0db456d836f15d20ef41b8804101ae05e407e854501422ad4140824f000602cc568880f034212ac5754281831e2b42050c0a1008e2bac001820b0e4109a61de89bc8233314447340fb942a2ad408c802f0a2e14d4286853f024a266406985a31332285455a811917a60ab456880fb19f6157a10ecab503fe083453a8cd315d507be0228b6119d22b6a02ccd271999002656f8893025a032c2d3800915d61e1c02c828515b500262d38adf112602d4023800914a209a45728cef13322534568400991262b7c023821d03de0a0400441ef8b4e2b7c449804715b607bc19b828595aa0d5c69041ef95b608740f7893b05030a645f741ef95ca2b7c44980b5005a045c4998a75038607bc568427f9a1a239a13cc14713a900262d380b512760c5c198832d15ca2b5408b835705f619c420d800919ca28841008a7484d30c5c198833715b62b54174835705ed099e2138b8684c30c741918adb05d62b5212bc85b18e1012610b8048847f00a4488422b88ca01e2110c20b016e1aea108c2110091086e12783a082f723a410d817b02f222b210dc8b902fa258210ac1cb0be5081e38381cd0dfd05b6284816c83f710fc47a41ed873e01720f4c057073e025c432831312c9061624a826f0309079635a884507b220ea0f1c121192d0686061868c833324240508dbc830b09ec0014171910627fc059887882930c9c1958b08818f119423080c30be9005e00b80c68143005c34a4089802e0bc2035c0170429017600b887a80b7005c43f4059802e2e1202bc01710ad013600b87fa8097005c37a4049802e1bba023c0170bc100f600b834e8057005c0154031802e01aa00ec01d15f2103457a401d8812142a00dc173118900665a28506802f005c00c8683007a19a437584830a06184c30c85850b422eec0f4801b0d1e0ab4025804706f635bc131862505ae095a00dc017003217c43234017807a006400b804d09aa0a1415e4017807a016c00c801b00620074332865d002e2f1433181db0c61007626a80490cf600643018672802f005c01e8057009601741d485090d020072024c01905c201640248b3907ba1b3a024c2ad0506135430986110afe16142878c5305260aa45dd8b3f1796012202cc2e1055a0a0c26a84830a062f146ba89390c2615fc2c28c5305262eec024c203038233ca018c059002e325c00c804909aa00c431184831aea186a018c01901ee00c433d404980b2005c64b803d0c3a1994018c031002e012c0238049086206640d98509096611c421a8969117e05dc4d9404d97d6199201ec0a10112005c02b805b029200f42548280807b118c00b804d0096011c01e84a30922129c16c8af114f62bfc48e84350ca500f600b805700ba0ea42848493007a000a0a4c0a1011200c400c804b008e05c45e8826104c60b6c0c281490342191c31c863c8343011c0248ba1176a2e4c0d786191afe06a20c2c0890cde022434780190c5e126c308890c82e3022400c81710d1e193c5be8611093618ba0b8c149050e316432b86390ca105260a486828143022400c80a10d1e191c34185f109061baa050c0890032028433781498c5a163433d40a1844a022400c890d0c222cec24d8b510c5d02260188be3045e00640268047011234dc1eb80a10c8e195c61086150d0615cc49186ea814300c45f1822f00320284315865108f21b7c27e40a1809a00c45f180471a6e0f5c1ad805b00ae09e416980190092122c61086150ae6028431e82650b3209044c389c7036e2392050c019009a00c45f180471a6e0f5c610861116e2143c2e886348113015c00b805d074500f6133864504ca195201ac5e7196500c609980310032005c1c4803507fa2ce46bc8616806b006400b83890d7a0fdc24285d316fd00c60188621006204cc00c88c70c3d00c60998019027a00c434588c70d1100c6099801900621b5c22886768063231c15f86c4803b016c02b827f02921ba433f86670caa0ab41418487047e191200cc6a90dee081c36d4017830a00f400c8089008e00c402b804d0096005c02d8281006a000c133826f129e095c31b835d003a02840b88440803b013402384c71139006637886f30032005c00d801d03421acc2f586d28343222c1eb86f30d821b4c1d685fb0bfe1744322414984ce000a01ec1ed03c6061401e86b90db61aa444583d7091e20840f2403d834206140a4803d01e6251201ec149051a06840c28af7009a2bc418d8047006202bc0258a7b0092267c0f681e3092a016402b803d00b60174017810b0b4614e42d6893314660e6c57f81fd03f61b540018421094a208436541498342061457b804d15e2011c01880af009629ec024899f03da125401e801b00b605244a2802f0216086c41281fb03b6294a10dc6d50d9e342432f41498342061457b804d15e20c6c02380310092267c0f184950292086c1d98aec829302bc1cd85b30b6a14ac2918cfd1a4a276c0a4889684370d5c0b0889683db078c0d081850d6e011c026849d06ea195c341804b14f6079c37541e3834206140238031009a2bdc1af8af0834306140f1804d008e0f5c1ae837f03421aaa0f4c6eb0cae079c34141e383c61bdc0f481e3030a016402b805b00ba07b435c8627037a) (ReplayFast.packedGroup 6 0x1aec062c1f9043a04b401840bd817e36c205cc04915ca00cc4cc83bb1a820dbc4ea80b90322317438e8893066a0cf407e40b9809624ec0198999142a05ac4de40ab80662664025893b02162b541ab8256811f0de402480331332012c49d80d3021633a456a80e10a72149c0478adf17aa347c0c88d7b112601b468d408f818602f2029c0331332012c6c9404980662664025893b01a6042c070808f15be014c5748033133202e44ea8179022a102c50a80c5009624ec29985390a7e17941de83e315b60cc405580490e0d0456019899900a62ba405c89d502f2023c56f804b1276034c085840b142a03844de8ce10a6614e41de852b15b60cc40558ab5054a2b4453a818f04220d8447340c5806626640298ae9017227540bc808f15be012c49d828d0b46318c29c83bd15b60cc4055829c8173014c574808f15be102c0a38a1480a702e40a380b900a6023c56f80331332012c49d80d3021600bc50a80c502d2157c03d8be100060de40708adb0a721b440fe820314ea083c52840c5817200cc4cc804b1276034c08580e10a6614ac09288e7018a067456840c5880205441ad8d0d112502e6029808f15be0f0c0198999009624ec4ea80c5142a05ac68189bd0a6614ac2a480b911ce045466e8166822b069456840b982d602e4680885d077e311a062c9d500a6023c56f83c3025e04544ea83d7018904560198999009624ec069810b008205a40bb88e715a2337440289b50b5e224c1bc8003156a02d456d82091b2103160198999009624ec069810b01c214cc2a489bd035e056c20888930baa095c03885e706a6176409d40538476012c49d80331332045402980c5142a04640aa89d502d633841578ab509d62bac11082010e4e2a4a0aac23b022a0464092c19b080504660628a1500662664025893b01a6042c473855f0232275407081510a661fd444941198672340a062c11900662664025893b01a6042c68e88e7018a05a40c389d518fa338a062c04b127600cc4cc886f1a26000c062826b0dc2224a08cc08f15be02e40928a14822b023c56f80331332012c49d80d30216010408c8125022a1472092c08f15be029c0578d130322239a08cc08f15be285405c80331332012c49d80d30082366c08ac321022900260ad8008815700cc4cc804b1276042c0178041008e13ac0018aeb01760ca445e4049851a00cc4cc804b1276042c0178041156a2f240248003017608245198d2306522b544f28aea811f012c49d833b011e275408c8125035e059c663835b18a2239c055845b188d049619d808f13aa046450a80331332012c49d80d302160cec04780e10a6614ac0ad889313aa341c1ad80a104fd0466019899902f205dc1428ae881f705a4694818306e20944568408f824a023c0668422811f00cc4cc804b127628540478017000613ac5758221064a0462047c04b12763504019855f1332338419d8ab517a6055415280cf15d629d407d808e82ab24145e940fb956a285408b804b127600cc4cc8041041a058407d811995aa0c7c08c412582a2224c57480331332012c49d80d30216051c50a8173024a2b6c0aa80e1135614cc1f0830b11cd058655a804b127600cc4cc8041064a083407d4155942a00cc4cc81730287012c4de893a824b2854019899902e6012c134893a82331f0c56d40b195d60c4c53a404b82ae012a039c14313a9012e0b0804b0066266450a810d0082224c05883b107662b9456a8bd5029a275406b816b00e201cc0018d4315b633d42a085450a463394135808280e70ec45ea8ae5009600cc4cc80cf00e60eec56d836b017b0cbc1d14073829a275450a803313320ec457283b315aa0c8c0868bad0b49012e05e8a14806701cc50a804b15d21024572840b15be0cec09283b11276044c1d78033022e0e4c08289d5004e137c2718d0306222bac55a8539101e2b6a08bc0b10156046444940bd95d210241d88ae480e702f4039804b15ca2b7c2038ae880e7055c6ef89d5017a2b9449d811701aa038429b815b112601cc0f1412186da2b6a039c04b15d205a40c488e700e614bc2a6869b1a1904561d78ad4817b04840828c091a2227540ad889301b224ec0b4818911ce02a408a8c470a5e02f42718ab4822b012c574835b06c6285c56d40bd8a6e034408a80e08097065c0c68c09032e063402580bd112602d40f18ade817b056c0cb404b95ca065c025889302aa068c4ea893b01aa0ae455a811d03422b6c022831d0a3a0824102821d1526294456a80bd10a106860d189d501aa065c06282b9156a04740908d1f04c22d8428e81f9041a1b8c575404b85722ad4572811d034627540cb8121031a012c56d826102022d3c01380d1127631bc56f825706ae2b540f7821d0a39012e15c8ab515ca047418e802d008a012c5198539034627540cb818d18e22fa449d404b8346275403882b9156a065c0908209041a08745498aeb0342012c56f41a39a22065a0d0c52915a9065e15c8281032e275455a8a1503462f5457281a1051e2fa449d816719a22d8416f8a93120a2bac106834c832f065c13e42b992a22b420d1cad10346302210ecab5040a0874528428f817202c40558adf1126334447342858e3a239a140c1a315a10986193826118de2b7a0d0c31d04c2102456d8c6f15d103f656a8cbf00822bac56a83bb02220c7c66080fd1526)) (q (ReplayFast.packedGroup 6 0x4fe3f887590eaa140c308850f0ba21fba03cc44503aa10ba015cbf102fa1ef4169802b0f361dec132884708f201e4112829b09f900ae40b884708ee05f43de822f17c604fc0a082d300123684079864309d20a842dd81cb047e0bcc01581d7052e21020bec77b033618142bf817d108e21143bd84d508b21f7a0bec17d0ef5066e59f884682fb1f7c42384d505060ab462984f703960fe20afc83d02be20a200dc17d0035065e1178bf88203067c080407980f230620b7c39d03d9043e435810f13a505ae4968dcd0745049640f816b02de04920b5c86902d621b2059c0b31755042e0cb8993021624d20cbc1111251061e194832b1195060e1048203148d040e0818be101cd05e63a587530e9a1d2434e84830ea105de00080aa82e7292454782351119059e1f3875d0e6a1d8c3a483050ed1058628480b082bf1e843f484991095055641b879303ce1f52078c2b7079603c413884ec807308a401c86d9099e315a0a4c0d5169203820a1c4d7098900be01782548257283455582df151d02e6271829c816b2bec57e8409143902be5d08b3d167102b631880b91a15029e2cd800280f32bcc16e407797362ce203ac0b500ea3144057407580f201dc4fa8075119a02b448f89fe80f302d40af814880ef01d446680ad13fe01dc6e98a3c80ef01d446680ad13fe02d403c827500ed01e603a88cd015a27fc03c824d143501e60b08155047601d446680ad13fe02d403c8335014d01e603a88cd015a27fc05a816102aa08ec03c80a79446351c05a812b147627ac0a1841c80f301d405a816102aa08ec05383a510b2106c03c842b13d6050c0e9416180ea233405689ff016a05840b384b11175059e03a88cd015a37244ff416180ea233405689ff016a124464d4155825628a4177832f00ea233405689ff016a05541188cb5199101d605a807502ab34bc05ac879016a28c40b8815f10f21d940aa80b514620da4151817082ab055443c80b5146205c4464817110f202d4518815f897228f20aac879016a28c43b28171048a32d45c7412b82560554482817082ab04ac482814993fe02b446680751a5d050e503815f142104ae0578855043e2fb425a8a3c815f214c51880af119904a66518b31097904960b9886282431f843f187d70db2184428785d10e8504661c4803b0816101c48b409f861e030c307809e822f1db413280c68193250c09584090402298a00cc48b003100de01b82b701da0a7201bc643006d031e06383e3189900de01b80c9019e21d401840c9806e2c8c06481170532138426e83b51b7a08fc19a82c90c520e146b58826822f2fec0a682a0819336945918299019200c402b8335073a2ec408b8dbd15e5032606680c9027a059a08bc109005200840e28351115500de08b80f3053a0a840988017043200dc27584e91b7a2d5c1648d6b04b60b7208bc33b027a03cc08b80c90376059a08bc05d053904560678ca681ff015c26140fd825a25f207dc9150812252a00ec01d1432145450d40c78f360f643c940c5875a17ec2ff84fd089a113c15340bd8c6207ec05cc1c51a8902c613d80fe81570b54004409f813e123c2fa40a188e6183427e408f948a252455c408b808a010c53f407388c208aa029c31d0291012e1e483cb006100fe17f806b085900ce12485fc805f0dc412880c719f10026004802f022e2852017c04915ca00cc4cc802f04ba0eec56d804b11ce064468f803e809701245728033133200bc1dd8adb04ba00240578d4315bd00be0048033133200bc02588e7015205dc03988928097051c0178169006626644ea817915d2056c01fc009112602d40598adf04362a4a017c03302862662004c0331332012c49d80d3021603840248ae50066266402983bb15b6022c56f840715d20c9c025893b021600bc02085391466002455a877f03fe08241068a5114ea2a4c57581c31b8a00fc1338315048611a2004c03313320104025893b005e042c0248ae501162b7c19385391466014c1dd8adb17aa0024001820b03fa02c2029c04915ca022c5ea808f11ce00cc4cc804b1276034c02985330a7e18fc0bb8278811702e456d832f0142023c473804915ca00cc4cc804b1276034c020884f017a28542af80ab1aa233841e285330a7228bc1868d9b128e14ac29385a715aa0b9c15788931a1a0bd417c806f06aa022c04184750b3e301205ec0a101722b6c1978d0481730124572803313320eec18e804b158224ea055c04b127600cc4cc855f13790286047803300922b944cc80b915b60eec1ad88e7009624ec05085310abe0334069810b008214740558ad50b56155a05cc08f009200cc4cc804b12760dac12e8d7113790286047804915ca012c49d803313320f1418e8adb137a0dac6b8408f80922b940478ae9080e2b7c0508317063a04842f440a180922b940478ae9080e2b7c05c830f0186102450a803304ba2664025893b01a6042c0178041017a0d6c1b6837115b60314183855705ce2b5419a80ab02523334050850d08fa275429f80fb0c7d03160198999009624ec069810b0b5502f6025893b006626646948c6d13a902e60248ae5011e00cc12e8999009624ec069810b02d231ac31f40ab866a0312047c04915ca023c18b83270e3a2b7a047c049011e2b6c05c8adf17aa06440a380bf13aa056c44980bd0156012c49d80331332) (ReplayFast.packedGroup 6 0x74c0358031085e085c09540338e2e00cc39482610e161ccc0f382690e6613c402180a483cf1c5c130873303ce09a63828bfd0e4a04cc61741e78e160ab426784c90e661c941d68bcd1672184c2bf8585055226f414940338e6600cc5b786150dfa09bc24085a903cd00ce130870b00661c1413486110bce09843998bfd0e4a04cc38b8bcd105509a63998bcd167100ce37e8733051a0ab42f68701006632ec10d403383c208bc0e987330e5a120c1bd82630066027c0fd426791120022130c7330e161c4c39684830be2029212ec7c9055a1eb2019cd8b0065058624a8160821b043401940b7816e00ca006c00d006505be0b78032816312540584259978e00ca094c129006502b60568032833306640194037806e00ca07fc0ff0065027e04f803284af256401940bd817a00ca01fc03f0065016602c803283b3076401941e983d200ca0b6c49502d9004e009803284ab09640194045808a00ca129cb81006509464af8032818b031401941fb83f600ca127c8210065093622f803284930ccc019422d845a00ca0c0c181006501ae0358032848b12542664243849e00ca11fc801006508d6455803280b7016c0194231892a2202115c8910065089643b8032844312541ca421f892a358210ec4950545086e3188032843335ac01942119b7a00ca02bc0570065083e4138032841b183c019420b9a1600ca104cbb1006508163008032840710fc01941ff84ee00ca0fec4b7006507de259803283e312c401941ef895e00ca0f6c4ab00650796254803283c3124401941dd891e00ca0e9c47d0065073e22480328387111c01941a3892a0ea20cfc4951641062625c803282e70e7c0194143873a00ca095c4bf0065046e2618032823304643cd80fb0f2619043c6411981f6040407d87370ba217fc593879482030f740ea40fb8f421e643c886a50c22179c5ee878a815b119405640c5891e258a052c1d30df902760b489bc807f019c01f401d803a23c2022c0cf12b9010e20b814280770b4c6d084dd001100ce01d81e50066010c0ea883a808700ec01986410076079401980c5103500ee42280450ffa027439187db006600ec3dc84d5008618142ff8585164e2eec2828b7d03c20fcc34087968077211402287fd013a1c8c05282d70f2e2df4308850f0075029602287fd013a35a4391409d807617fc5938d4f108901163ed803b0bfe2d2c5d08776808700cc27c8477102500ee6198032806b057450e40338fce21340b08033045e00d439882d71072210c1f7850916722bf430983ff0b0a1a040f08bbb15e61efa019c84d1072201c1f18b390c222cec0194035909a20e401a803b01f205a40218da105a62ff45f382dd131d010e41c88070586210a01dc8390f7e30ac1fe858512cd00d641c88430586201c117803b0f7e2f8c09981b3006900ee61585850c26161a01ac3fd168634ac2a88453006900ce5d08780804b00ec08c80fa80430eb41e0401f8406068a00ec01d03ba32b400f8021003a327c00f8021003a00cc0ee8253013a0e6200ec02103ba067c0c4804515de285c4d5801c803f00840ee8025003e062461d401f8086077408d804313ea008401285fd014a298c00f804303ba2f94080402580860774012811b833e29da04ec11b1af500960218a77008602744fa824b0256298a010c043008a008453e836d004a2a02095c04303ba0b7c6568a68804b010c538815d13ea010c2068a8509b62a22010c1dd004a094c0104025804a026c60381dd03122d541cc402583ba32b461e8107004a16541cc410185be29a204ec8eb03b900860cf8101013a00840fb410180c2017c0f880250201046e00f8c0082270b1c487410d9bc21272072c8490f0a07343e040d98efa0ffc56240cd819a2f043c840cd907a1f4c2458b6d0c2a15cc3b789231069032e3e687d10c661f6205bc4bb066a209a059c163076901be4438abc80930174055404189d20574024400d819a032a002c009025600142748aca800b04ac0028a0d151e0034446802d001202dc08d84e7159e082c195804104de05cc621841b1961010610580b7005a21f4292832b023602cc6ed840d081201bc4e88ac9159a3504470400d80860104536851b131d0016002800309ba04aa002ca0d02560024002898f03da04340208009016e00340e780e4801b22340b98a4904060032002ca0d0012223409581cf038605cc0f68005126203646c14005816e0a3408980050019070e0958a0d0012073c0e181ed01c9073e10581ce83db139c2748acf06562b2a0e7c4e7159d070e0218a6d038632f2072c0b7051a0a64498811301c90036016828d01661464214800d0ab624c40e782991491032e06580bf0981079e237871683ab061c438411d86560c8c20f40bb83a606cc0f383df0246075c0c385a10baa184459b86d90eb6075424a86490c96061c2ea8413064e075c2d082e305ca0aac104811d0176368451987470b8230341e385ff0c820eb42e28b2b0b6d075628480090eb60b4c0ea874683cf00ac0f386110a1e1d8427e41e78a061dd20f1c6191671075e2e7860b0e9d075622a8178834b069460641d38dfe1be423b84fd0bfe1bec5938502838b0f942e341a58bae11520d1c2350165068601081da833b0fbc062419b868a0f420a4c0710291061e2f3850f0e9d014e42f818700a62c520bec2d30011))) (q (q (ReplayFast.packedGroup 6 0x35742e48461015a11940948d97078604f404780f5023e0414279802701a200ec0398dcb000e0f5c0ca8bc10232033401080190055001e0be808b036e01d448d876d0f6a0204003408b800202c40da8aff0116294c1f88aec8163287c44d891b09de282a047c1ab034e0ffa035c4df04210006000808f01d21d1404780e902f201ac01980b116de184c2c28c2b0edd03a603580bb011f0004444808e8163000403580b11112023c05d40b19112023c3c2406b80d603a444480b1111203aa07cc44111f503ae00080e902ee2dac088808f04c61e14236817880d703a4000806b0f661f3c4148d570ed501ae07c838f00d6222400082d70f0605740758dcd125a068c57b4111811e1d1207cc16101d303a444480f909aa0004047874081f303a46a9802a81d303a45e0806a81ef0aec05540eb8cea087457b40e982da0f742f1803a815f1f043c287e905060ab4057884909ee15f42bf8b4b0b3a2e84404878301cf35bc01940af84ce1f043f482ad015e1e0c019821b0366281463481470ac6076a057c809107a00ec4238bdd0b9e2e4c60d40478f222f743cc403b808e207402387cb01ce0f9c0238817015e04fc35186a70bfe17141e785d902660d241a5803b05120a2c1418da70f5e05a45fe403b808e205c057813f03d6135401d87ae815f039c2ff8b4b015d039e023895b09f902be02387cb17421da2053cb691939011e05380af017600cc02383eb020203a43c4404781ce08bc057810101d62f8c0538033008e02ba075c0a7006606cc05783eb03c61554080813302fe1f1407c83e681d3078c289856d08f2122c6108265044e15d41e98bb30482184411c8d250a1e14945e5855919d9029e07b86110a1e039c5e080af014e17440b340a781ee184428780af014e03a426a85d10e79029e05380e701d6077409e82d3006e2bcc2b18467021a31041048c5481d703ac07bc0e717822df408c40eb815e039c09e8c17014e2f0408c86150c2215ac28780e909aa1eac39e8215043503a627d80ae814f03a401980e7015e222413380a704c608c4240815d0bb60fd42058a1c814f222405340e9815e0fac2ed40e781d205e407380e9827e114405740e7815e04fc2c687c6815f1f24073813f01d602bc3b340e781ce1f2416987ad04ba1d9c2f6878b178203a2073c7670f92039c09f85f109062062073c0e7167203ae1ee881481cf185c2a986150ae6039c3e480eb0f161e0c0198bfd036604cc5a183e681d71f24491881881cf1f243d6876712421e2c073813f0f0603a601983eb10e5039e212881881c306a4060809305b1036e11a84ec816b0b6405a40d78fd20f8c3e940d383a60c0203dc07b006502960198bcd0149032e33c8c1f023501ee03d801a80fb07a40e1805a80a30144698807d0469006e00d88988193032c3f2409d8182055c0648afd0e3e2bec4cf83b9013a2512064c0c102ba2b34060888902b6055c0ae877d0e3e06b40dc81bb00ae2b2c0b48907019225844338903133a01c4638871b065614cc2df854907b204ea064c16907720274485840701ae24fc064836d1279024604880328193044467a831d07762eb2048c17b0122030205fcc4105da0df2048c0bf037a049c0338d130e3e250404880bf1a2636ba048c71f13362be42fc87ed15dd02266f58252810707bc04f407f8b2e00ca02cc2d51599006e00d88ad02ea25c202ac0330e3e100c44c405180fe0da469840478f5203dc3e2400b97fe0022001c0d30016039c001803300160b5c0b984dd0286230c0ee820b008e01042d7823f1b5d011e0018033001604f40d48c5109ba000c019800b02e604f40d4809903ba0b5c461820b19620db460381c9055600bc019813d035204d41628cf908d60b5c08c804714b61ed42b386cc808f1db43a18047019a1d9c3c2804f0ef1011e2698c130cc100be1d980eb0111005e2b583d28017138426e800300660b6411d8c4f0286002c0b78017008e04b40cc82131b0d005e01982d502860d6c4d7814d12260ed411f82fd1882016420d824905822d5c0df8017005e284c2048ae6805f0cac1e385c30b7a15ec295843d00a2080404888d4802f29bc56b805515c5002e0b981430262005c37382111b0d000e0b7816909ba2d64363816909ba0b7411d8b5903ba090c1b68c45005e31441058cb109c6165c5ff814d0e3e0a540b88cb90ebe000c48088af0191000e00880db0006158413985790aee14dc29180830016038446e895481cf0b4c01b40d380020912060c0e7035600ca017c1ed005d02961ef8846811f06141378003014a00cc055819f0b92081c592814100122ffc0a7814b028a28744cf8897128a17bc074892f0362034c01680c1044235cc10f8ceb1a82023c53d849714a623040e08520840f02ac0cf8bb70066028c5ca8430814b2f04055406b911205da019c20700d61c7c0198b390c22143c59f80a480d7081c019810100d61c0a103c70d006601ac38384d504c21cac5e586050afe081c629426180d61c1c156828300661354130821b03961c64148858317b50986019806b04c21c1c64286070b520294137871908fe11ba130c03300d6098426a81010e0509866a9803280d701ac019803b0e1e1c44320813e83cf0b4c07988ee80d70294019822900d61c344b58b5080d700cc03584cb194a18ea035c0330c72359c3844043807e) (ReplayFast.packedGroup 6 0x16c1164013800206e40dd8057005200ec0ab815d075e3104013804d00360cd4009802d09ba077c1c689270f6a1dcc573893715b2293c56e8397094100b60ab815d11dd004e00080130039009e03483af005a0c0401381b90052051c082809c805b00040dc81bb000a00a40ab81d3043607645bd8217005a1df448c802103c2010a016c0050052051c0ae809d03a223ac010823d018d00a60c6819102ae051c0ae815b07fe0d6c4708931111a263c4e880a919fa31ec63b4005828e0574165815d028e055c0ad8193031600a415d81690efa0014447810b13a6052449b4029831e062c0c9814702ba0004001825108ce0b3a011c0c70d9a1db43f9811709ea2a3c45287b48007000c00283c3035e00ec1c484150baa174c59d850f164e008c3b687f30ba22e8406b40238bce2ce40158b4117ba20f2001c09d000600040a18029009a06e4011817300ae36bc27685f903de0374016818f013900b60ee823f070e01e401e4029804600040b980c1035226bc1b48d6d000a0b1464080da80470ec40ab80c1000600040a681a90186008c27680ef00ad008e0a681a90002058c0c481ef03ee00a448780010352008c028402981860db40a18cf9013200bc07781c70061008e0d4809b0ef9007600e877d02fa011401680df02d6008a00ec77d008a00b405a802d008a037c000801d120a13b40f881e10eae02dc2dd85c8803b011401680df000200fc0e18cc7039e00743ab8d81005216ec0554029812600040f0820b0476037c6668027005204243af8169020a03840a98cb901f100fe00081e10416011401680df003a13b4108816b01e616ec15a8919199a024c0148c3e805b00041d7820907920f2c002877d105a078402d802d09be046c6cc8cc711660b5403088cf11fd00b61e583c90002016c27184df0002078408d8211116636fc5ab825a804b341c48c401d803a057412f8ae8803b097c00e402389da33145de402185b2016200fc07101aa14d42a580e302720a3407b401d975e00ca00dc03f0061005e1fd8c288023001c16981471b6d003e3c282650f41002e0ae8dc2800f00cc000800707fe002c16e80170022003c62881510959003e000800707fe002c16e80170022003c01984ad058e1e7a008c1070146009c1b2806701a60832007c005000e0ffc12f800b002e0ecc517801d0066112c4ab8011001e018c034831717be021c5fe812502b201b40d0802d003e06cc4f5400f8002002c00383ff04be08642258017101607ec1d98301004600a4043806100be042400782c716b6243a007c0010016001400383ff04be08642258017101607ec1d983010052008c04380610212255c0b88a2f003a00cc5fe8159125a060c01280df09b2014c0d9800e802f001c1ff800500660ed45f4814d02c6043a005c001000e0ffc019800b00360304035819716e6040c0308255004207ca005c03312ae002a003c0050806005c00380650769001e00b80070806000402a806597d205340604055982201540be82d311dd01560ee8467017a0222010c2331821005e00384030002005c16e809703fe060200bc005000e100c00082dd002e0084620822504960dfa010c3b5016605345fd401783ba080c0e18057017e03bc1da4007800200cc0028403000e005c0c481fd09da32b4001801a802f001c38f84030066005c01084ad0006044a010c00103ba0b740518107045e096c032853a802f100c0198055001709f41ea40078e3e100c00080050106027c0f684ed195a000c57e40058002002c00b800707960f2460484030122008402a800500b601ea002cc5102a60012010c00100e9001e00b84db000d005e000803b004201f42748da100e62f0400b407d80e62f04005803b003205f400bc11900fa005c01d808b02f204840e680b10f45022e01d8bc10232031414180ad0e86374420b80a10116147c0ea8770814300ac0508778818b00ec5e08119016200ac05087ba8163022c0ea86410f6d02b65e08119055a0734056808b107d02b626a8c248117033402780e4802f00ec5e08119002e022c03f85650ad617142cf8607011e0ab4602408f807617440668bdd0f75022e01d87430116023c3a387450e82067439f408f9ba2314a045c57d0afe17143028bcb019a02065ee877880ff11ec1e9401782f211ec00b85cb00fe00ac5c587d480ff1854610407d8eda1ed436681cd09ae2f3c2b4856b0afe181c6298c2701ad01ce26d807280eb32645ca8d15030101ce201800b000201cc38f8143008a0f2c604808100062ef2039c0010016077420180c507960b7403e8074808b0574004400b8002011426d83cb00162e5464c84df0235002e02284db07fe01cc0058c0900fd0206000805b05b901d602d811a80e70ffc0228c09006602440398147003501ce0228c0907fe024426d80331a5224ba035c0c117be0152022c4db000201145e08b5507920ffc09e84df00d60b3c2308465041d01ae0008bc11aba05f42e481f50efa01ac23581f1007603644518b1901920e2c15687b080d700043be820f03ca0ebc01d8165160622841ab8b18808b01ac26d877d07fe01145de406b800213a4275817d02d6046a022c001045606e40dd83a301fd00861d7820880330004101821b03a6077412c8115049d001e09e82d10596137c0ae800100d6119c12b804503f2033c1c48bc102fa)) (q (ReplayFast.packedGroup 5 0x7740e98203049e081427681730091005e0018bcb0bfe171401d8bdd0ff100560068009006606cc16d8034801b000c0068033002a00ec61385ff164e353a00ac0010006003405d8479003a07741ad803303660024169802b07be17440c384190c0e17541c485dd166e093c1e18015002300040d9847907be10640c385d5166e0c9c2e885ff0b8a181c2d881d70b4206946b782af002219ac33682b10b6e2f7400b401582421e9459a82f301650036001800d003600ac5e0801908e613f42ff85c50c0a161400a40218faa1dc44918836802b2f0401d8bdd00120b4c3ea87b702aa2eea006cbc10232000c2458101000b00142ff8b2708661e3a001c03b0042000c007800d009e0052010c4030042008e003815d028e2fea010c0a517ed00563dd87dd0156003c5e0802101f5003606680aa8007000400d8003002a080c0064015801e20bc001801b1672185c28880f306b605a40be80f1004613b41e183c9053e072c00a8389081d0056000803b001e20bc59c86110bce18542b5811b0196016c00a824705b2011c44b88ed00fe0aca011c001055605bc03b82630235003600081dd03860034275816f00ba16ec04a8380801b03cc26f82708007000c0be803303660b6c50e4003801a000c011812d025e13b2011c001192e2e5408d401d880a0072006c023014a00342018afc801b006c0128001037a100c006402581da04b41db82da804700040dd81b900ad00864908778802306c413682e4801f00043c287e9001e20245d085910ad616c4114801104120bcc10d81cb0406074c01d847b00fe08dc3d0826303c204ac1c4802306b1003e000801104121e143f48021178204f43d0800f044e212c49188310ae21f042ef8af305a600dc60b815f18821194233810c8043000441e80330022086c3f48007080630f40e2802102ba0b7407e80ae80470d144234021800e051c5fe401180421e1401188091b420b4c15a8da51ab204f400840238fd22e842c985cd107a211c5ee803a80431e1442487e90f82039414184d7055a314c2c0857d0afe1e845a5859d174220245e080e680370ffc00e401397421f72002cc270075000e002818f0316064c0ab8147037605a4001877d004a055c0ae80131b5e31041608937137a2652009c03b02ae05740ad804100960ebc03781f9111e2b74471822307220212001c013031e062c0c98001037606e40ee800300860dfc6f584db1b5d004e00081b90376015c0c7818b032600740ee8003049a0e0a002c15702ba004c6d780b9002636bc01d815d02b62b1c68384db0376004c6d7804b0792000410480050052055c0ae801b0046008200dc0010372) (ReplayFast.packedGroup 4 0x1d8001000600144178b390c22179c59d8007001200e40094009807602043b740078ffe013c3fb40018002079c0028023019a001c08c8003105e2ce4308850f0bce002401d808f17ba24843ee40098ef2013c01d4005801a000c004811909160012004c009000f2f04117800b000d002601d8c270bfe2c9c0068009000500360808003801a000c007802b0efa075c5c980110c8200ea008c7d50ee22e843fc400d800600ac01d800f174a061c2ea864110461dc41f4834700662f043c94003801e00ec61386070ae600ac3208003001a1fe45e08021023100360078641184e17fc5a587d517421dc2001c03b001e309c01586410bfe17141ad80330246066c09980330056003c3fc8bfd0faa004405d40018002000c0808001001a000c01d8c270bfe2c9c004c503121a1f62000c01b00060024015800d000200ec26986410ff21f546b38770800300041d7803b04121904419400986b600540b4800d0012005c0ae815302c6059451c89e112a6227c0db801f00e214b404688f9189e2bea00bc003001a00640158017003a02ac0008bcb0bfe171408e800901e616ec179841f087213b40b7815d0076054c2218b1717ba04dc2df401d8006048414384730e86029c27e40178032005c40140198002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17865 : (runProg 6 (evenMask 217) (s17865,get4 s17865 0) p17865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h48 h64 h78 h86 h91 h96 h106 h110 h112 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5565 u109 109) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z7432,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3874⟩,⟨⟨Z244,Z6823,Z244,Z244⟩,⟨(R (R Z1234 u86 86) u96 96),Z7620,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,(R u53 Z2808 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R Z540 u91 91),(R Z7043 u30 30),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1761 u102 102),(R Z7807 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z3232 u59 59) u64 64),(R Z4935 u126 126)⟩,⟨⟨Z732,Z7224,Z732,Z732⟩,Z2026,Z3568,(R (R Z5188 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5721 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z7462,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2582,(R Z4092 u109 109)⟩,⟨⟨Z330,(R Z6882 u64 64),Z330,Z330⟩,⟨(R (R Z1339 u89 89) u122 122),Z7680,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R Z2885 u64 64),(R (R Z4508 u102 102) u126 126)⟩,⟨⟨(R u68 Z577 68),Z7105,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1831 4),Z3359,(R (R Z5028 u107 107) u127 127)⟩,⟨⟨Z749,Z7269,Z749,Z749⟩,(R (R Z2077 u102 102) u112 112),Z3619,(R (R Z5312 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5827 u109 109) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1153 u31 31),Z7499,(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2704,(R Z4167 u86 86)⟩,⟨⟨(R u68 Z366 68),Z6934,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z7720,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2909,(R Z4608 u107 107)⟩,⟨⟨(R u78 Z633 78),(R Z7142 u31 31),(R u78 Z633 78),(R u78 Z633 78)⟩,Z1871,Z3424,(R (R Z5080 u86 86) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z7306 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2212 u59 59),Z3729,(R (R Z5417 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6747 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,Z7573,Z1181,Z1181⟩,(R u117 Z2741 117),Z4290⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z6992 u30 30) u31 31),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z7760 u30 30),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,(R u124 (R u123 Z3087 123) 124),Z4679⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z7179 u31 31),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,Z1986,Z3505,(R (R (R Z5130 u86 86) u102 102) u109 109)⟩,⟨⟨Z917,(R Z7391 u64 64),Z917,Z917⟩,(R u48 Z2406 48),Z3799,(R (R Z5497 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5586 u126 126) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),Z7442,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u48 Z2461 48),Z3878⟩,⟨⟨Z281,Z6837,Z281,Z281⟩,⟨(R u57 Z1250 57),(R Z7631 u64 64),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u53 Z2820 53),(R Z4388 u107 107)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z7052 u64 64),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1789,Z7821,Z1789,Z1789⟩,(R (R (R (R Z3314 u96 96) u112 112) u126 126) u127 127),(R (R Z4958 u91 91) u109 109)⟩,⟨⟨Z736,Z7233,Z736,Z736⟩,Z2030,Z3582,(R (R Z5250 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5752 u126 126) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z7471,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2602,(R Z4120 u127 127)⟩,⟨⟨(R u4 Z335 4),Z6902,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z7687 u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,Z2895,(R (R Z4512 u102 102) u127 127)⟩,⟨⟨(R u68 Z586 68),Z7116,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1837 4),Z3380,(R Z5045 u126 126)⟩,⟨⟨Z753,(R Z7282 u64 64),Z753,Z753⟩,(R Z2081 u112 112),Z3641,(R (R Z5355 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5862 u126 126) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R (R Z7522 u30 30) u31 31),Z1161,Z1161⟩,(R u124 Z2710 124),(R (R Z4185 u86 86) u127 127)⟩,⟨⟨(R u68 Z373 68),Z6940,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z7735 u30 30) u31 31),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u57 Z2917 57),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u78 Z683 78),Z7153,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u53 Z1888 53),Z3441,(R (R (R Z5090 u86 86) u91 91) u102 102)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z7340,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u124 (R u106 Z2282 106) 124),Z3737,(R (R (R Z5452 u91 91) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6761,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1191 32),Z7585,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4308 u126 126)⟩,⟨⟨(R u78 Z472 78),(R Z7006 u31 31),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u1 Z1663 1),(R (R Z7767 u30 30) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z3097 124),(R Z4696 u115 115)⟩,⟨⟨Z705,Z7189,Z705,Z705⟩,Z2007,Z3530,(R (R (R Z5137 u86 86) u102 102) u127 127)⟩,⟨⟨Z938,Z7399,Z938,Z938⟩,(R u48 Z2410 48),Z3827,(R (R (R Z5508 u91 91) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5679 u102 102) u107 107) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z7450 u30 30),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3882⟩,⟨⟨Z306,(R Z6846 u30 30),Z306,Z306⟩,⟨(R Z1310 u30 30),(R Z7649 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u117 Z2836 117),(R Z4420 u127 127)⟩,⟨⟨(R u4 Z555 4),Z7070,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7831 u64 64),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z3337,(R Z4971 u109 109)⟩,⟨⟨Z740,(R Z7250 u30 30),Z740,Z740⟩,(R u48 Z2041 48),Z3594,(R (R Z5283 u107 107) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),Z7476,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R Z2610 u113 113) u122 122),(R (R Z4142 u86 86) u102 102)⟩,⟨⟨(R u4 Z345 4),Z6914,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1400 32),(R Z7694 u30 30),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2901,(R Z4536 u115 115)⟩,⟨⟨(R u68 Z592 68),(R (R Z7128 u30 30) u31 31),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1853 68),Z3386,(R Z5052 u126 126)⟩,⟨⟨(R u32 Z766 32),(R Z7291 u64 64),(R u32 Z766 32),(R u32 Z766 32)⟩,(R u110 (R u106 Z2175 106) 110),Z3675,(R Z5368 u115 115)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6716,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1169,(R (R Z7530 u30 30) u64 64),Z1169,Z1169⟩,(R u53 Z2725 53),(R Z4224 u109 109)⟩,⟨⟨Z387,(R Z6945 u64 64),Z387,Z387⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z7740 u30 30) u31 31) u64 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R (R u57 Z2929 57) u59 59),(R Z4634 u109 109)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z7164,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,(R (R Z1919 u102 102) u109 109),Z3462,(R (R (R Z5097 u86 86) u91 91) u115 115)⟩,⟨⟨Z887,(R (R Z7353 u30 30) u31 31),Z887,Z887⟩,(R Z2319 u46 46),Z3756,(R (R (R Z5476 u91 91) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6779,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),(R Z7594 u30 30),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u53 Z2757 53),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u106 Z482 106),Z7019,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z7781 u31 31) u64 64),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4716 u126 126)⟩,⟨⟨Z710,(R Z7193 u31 31),Z710,Z710⟩,Z2013,Z3539,(R (R (R Z5164 u86 86) u107 107) u127 127)⟩,⟨⟨(R Z966 u115 115),Z7411,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2414,Z3837,(R (R Z5531 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5700 u102 102) u115 115) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z7456 u31 31),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u57 (R u53 Z2518 53) 57),Z3886⟩,⟨⟨Z322,(R Z6862 u64 64),Z322,Z322⟩,⟨Z1328,(R Z7666 u64 64),Z1328,Z1328⟩,(R Z2880 u64 64),(R (R Z4496 u102 102) u115 115)⟩,⟨⟨(R u4 Z563 4),Z7079,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),(R Z7841 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3352,(R (R Z5001 u102 102) u127 127)⟩,⟨⟨Z745,(R (R Z7256 u30 30) u64 64),Z745,Z745⟩,(R u48 Z2047 48),Z3614,(R (R Z5290 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5812 u107 107) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),(R Z7482 u64 64),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2666,(R (R Z4154 u86 86) u107 107)⟩,⟨⟨(R u4 Z352 4),(R Z6923 u31 31),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7703 u31 31),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2905,(R Z4552 u127 127)⟩,⟨⟨(R Z620 u14 14),(R Z7135 u30 30),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u68 Z1860 68),Z3417,(R (R Z5071 u86 86) u126 126)⟩,⟨⟨(R u78 Z785 78),(R Z7298 u31 31),(R u78 Z785 78),(R u78 Z785 78)⟩,Z2196,Z3692,(R Z5393 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6734,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R Z7560 u64 64),Z1177,Z1177⟩,(R u53 Z2735 53),(R Z4252 u127 127)⟩,⟨⟨(R u65 Z415 65),Z6976,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z7751 u30 30),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,(R u124 (R u123 Z3083 123) 124),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u78 Z692 78),(R Z7172 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1945 u46 46),Z3491,(R (R Z5110 u86 86) u115 115)⟩,⟨⟨Z905,(R Z7368 u31 31),Z905,Z905⟩,(R u48 Z2402 48),Z3763,(R (R (R Z5483 u91 91) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6790,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z7603 u31 31),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u53 Z2762 53),(R Z4346 u91 91)⟩,⟨⟨Z512,(R Z7030 u64 64),Z512,Z512⟩,⟨(R Z1736 u42 42),(R Z7788 u31 31),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4909 u86 86) u102 102)⟩,⟨⟨Z718,Z7200,Z718,Z718⟩,Z2021,Z3547,(R (R (R Z5170 u86 86) u109 109) u126 126)⟩,⟨⟨Z970,Z7423,Z970,Z970⟩,Z2418,Z3861,(R (R Z5558 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5576 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z7433 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),Z3875⟩,⟨⟨(R Z249 u14 14),Z6826,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),(R Z7622 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2817 53),(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R Z541 u107 107),(R Z7044 u31 31),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1770,(R Z7816 u64 64),Z1770,Z1770⟩,(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z4944 u109 109)⟩,⟨⟨Z733,Z7225,Z733,Z733⟩,Z2027,Z3570,(R (R Z5189 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5724 u107 107) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z7465,Z1018,Z1018⟩,Z2585,(R Z4104 u115 115)⟩,⟨⟨Z332,(R Z6883 u64 64),Z332,Z332⟩,⟨(R Z1340 u122 122),(R Z7681 u64 64),(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2891,(R (R Z4509 u102 102) u127 127)⟩,⟨⟨(R u68 Z580 68),Z7107,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1833 4),Z3373,(R Z5032 u109 109)⟩,⟨⟨Z750,Z7275,Z750,Z750⟩,(R (R Z2078 u102 102) u112 112),Z3620,(R (R Z5319 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5833 u109 109) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,(R Z7511 u64 64),Z1156,Z1156⟩,Z2705,(R Z4174 u86 86)⟩,⟨⟨(R u68 Z367 68),(R Z6936 u30 30),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1472 u30 30),(R Z7722 u64 64),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2910,(R (R Z4614 u107 107) u126 126)⟩,⟨⟨(R u78 Z680 78),(R Z7143 u31 31),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u53 Z1874 53),Z3425,(R Z5082 u86 86)⟩,⟨⟨(R u65 Z840 65),Z7330,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2242,Z3730,(R (R (R Z5445 u91 91) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6748,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z7575,Z1182,Z1182⟩,(R u117 Z2744 117),Z4292⟩,⟨⟨(R Z464 u42 42),(R Z6998 u30 30),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z7761 u30 30),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,(R u124 (R u123 Z3088 123) 124),(R Z4686 u126 126)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z7181,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,Z1995,Z3506,(R (R (R Z5133 u86 86) u102 102) u115 115)⟩,⟨⟨Z922,(R Z7396 u64 64),Z922,Z922⟩,(R u48 Z2407 48),Z3806,(R (R Z5498 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5654 u102 102) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z7443 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u48 Z2463 48),Z3879⟩,⟨⟨Z302,(R Z6838 u64 64),Z302,Z302⟩,⟨(R u57 Z1251 57),Z7641,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u53 Z2821 53),(R Z4392 u109 109)⟩,⟨⟨(R u4 Z548 4),(R Z7059 u31 31),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1790,(R Z7822 u64 64),Z1790,Z1790⟩,Z3321,(R (R Z4964 u91 91) u126 126)⟩,⟨⟨Z737,Z7235,Z737,Z737⟩,(R u48 Z2032 48),Z3586,(R (R Z5256 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5790 u107 107) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z7472,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2605,(R Z4124 u86 86)⟩,⟨⟨(R u4 Z339 4),(R Z6907 u30 30),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1394,(R (R Z7688 u30 30) u31 31),Z1394,Z1394⟩,Z2897,(R Z4520 u107 107)⟩,⟨⟨(R u68 Z587 68),(R Z7117 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1838 4),Z3382,(R Z5046 u127 127)⟩,⟨⟨Z754,Z7284,Z754,Z754⟩,(R (R Z2082 u102 102) u112 112),Z3644,(R Z5357 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5868 u115 115) u126 126) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R Z7525 u30 30),Z1163,Z1163⟩,(R Z2715 u115 115),(R (R Z4187 u86 86) u127 127)⟩,⟨⟨(R u68 Z377 68),Z6941,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7736 u30 30) u31 31),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u57 Z2918 57),(R Z4626 u109 109)⟩,⟨⟨(R u78 Z684 78),Z7158,(R u78 Z684 78),(R u78 Z684 78)⟩,(R u53 Z1891 53),Z3443,(R (R (R Z5093 u86 86) u91 91) u107 107)⟩,⟨⟨Z864,(R Z7342 u64 64),Z864,Z864⟩,(R u124 (R u106 Z2284 106) 124),Z3738,(R (R (R Z5453 u91 91) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6764,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1193 32),Z7586,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2753,(R Z4309 u127 127)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z7007 u31 31),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u65 Z1689 65),(R (R Z7768 u30 30) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z3098 124),(R (R Z4704 u115 115) u126 126)⟩,⟨⟨Z706,Z7190,Z706,Z706⟩,Z2008,Z3531,(R (R Z5146 u86 86) u126 126)⟩,⟨⟨Z940,Z7408,Z940,Z940⟩,(R u48 Z2411 48),Z3829,(R (R Z5523 u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5683 u102 102) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z7451 u30 30),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3883⟩,⟨⟨Z315,(R (R Z6847 u30 30) u64 64),Z315,Z315⟩,⟨(R Z1311 u30 30),(R (R Z7651 u30 30) u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u117 Z2848 117),(R (R Z4484 u102 102) u109 109)⟩,⟨⟨(R u4 Z557 4),(R Z7072 u30 30),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z7832 u64 64),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z3339,(R Z4977 u126 126)⟩,⟨⟨Z741,(R Z7252 u30 30),Z741,Z741⟩,Z2042,Z3595,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5806 u107 107) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),Z7477,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4143 u86 86) u102 102)⟩,⟨⟨(R u4 Z346 4),Z6915,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1418 u60 60),(R Z7695 u30 30),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2902,Z4538⟩,⟨⟨Z599,(R Z7131 u30 30),Z599,Z599⟩,(R u68 Z1854 68),Z3412,(R (R Z5056 u126 126) u127 127)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z7294,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,(R u110 (R u106 Z2180 106) 110),Z3689,(R Z5371 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6725,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1172,(R (R Z7538 u31 31) u64 64),Z1172,Z1172⟩,(R u53 Z2728 53),(R Z4236 u115 115)⟩,⟨⟨(R u1 Z389 1),(R Z6958 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u78 Z1532 78),(R Z7745 u30 30),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u57 Z2951 57),(R Z4636 u109 109)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z7166 u64 64),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,Z1928,Z3465,(R (R (R Z5101 u86 86) u91 91) u127 127)⟩,⟨⟨Z888,(R Z7359 u30 30),Z888,Z888⟩,(R Z2320 u46 46),Z3758,(R (R (R Z5479 u91 91) u107 107) u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6781,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1205,(R Z7595 u30 30),Z1205,Z1205⟩,(R u53 Z2758 53),(R (R Z4324 u91 91) u102 102)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z7021 u64 64),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1712,(R Z7782 u31 31),Z1712,Z1712⟩,(R u57 (R u53 Z3122 53) 57),(R Z4720 u127 127)⟩,⟨⟨Z712,Z7195,Z712,Z712⟩,Z2014,Z3540,(R (R Z5166 u86 86) u109 109)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7416,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2415,Z3840,(R (R Z5551 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5704 u102 102) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R Z7458 u31 31),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2560,(R Z4052 u86 86)⟩,⟨⟨Z327,(R Z6868 u64 64),Z327,Z327⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7672 u64 64),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R Z2881 u64 64),(R Z4498 u102 102)⟩,⟨⟨(R u4 Z564 4),(R Z7081 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1825 4),(R Z7842 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3353,(R Z5004 u109 109)⟩,⟨⟨Z746,(R Z7262 u31 31),Z746,Z746⟩,Z2053,Z3615,(R (R Z5291 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5813 u107 107) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,Z7486,Z1129,Z1129⟩,Z2670,(R (R Z4158 u86 86) u109 109)⟩,⟨⟨(R u4 Z353 4),Z6925,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1447,(R (R Z7704 u31 31) u64 64),Z1447,Z1447⟩,Z2906,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R Z621 u14 14),(R (R Z7136 u30 30) u64 64),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u68 Z1862 68),Z3418,(R (R Z5072 u86 86) u127 127)⟩,⟨⟨(R u78 Z786 78),Z7300,(R u78 Z786 78),(R u78 Z786 78)⟩,Z2198,Z3719,(R (R Z5395 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6736,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R Z7565 u64 64),Z1178,Z1178⟩,(R u53 Z2736 53),(R Z4256 u91 91)⟩,⟨⟨(R u65 Z424 65),(R Z6981 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z7753 u30 30) u64 64),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u124 (R u123 Z3084 123) 124),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z7173,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,Z1977,Z3495,(R (R Z5114 u86 86) u127 127)⟩,⟨⟨(R Z911 u86 86),(R (R Z7369 u31 31) u64 64),(R Z911 u86 86),(R Z911 u86 86)⟩,(R u48 Z2403 48),Z3778,(R (R Z5484 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6791,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z7604 u31 31) u64 64),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,(R u53 Z2763 53),(R (R Z4352 u91 91) u115 115)⟩,⟨⟨Z514,(R Z7035 u64 64),Z514,Z514⟩,⟨(R Z1738 u42 42),(R (R Z7790 u31 31) u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4916 u86 86) u115 115)⟩,⟨⟨Z720,(R Z7201 u64 64),Z720,Z720⟩,Z2022,Z3550,(R (R (R Z5171 u86 86) u109 109) u127 127)⟩,⟨⟨(R u4 Z973 4),Z7426,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2419,Z3866,(R (R Z5561 u109 109) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5579 u115 115) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z7434 u30 30),(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),Z3876⟩,⟨⟨(R Z250 u14 14),(R Z6828 u64 64),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),Z7624,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2818 53),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z7048,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1782,Z7818,Z1782,Z1782⟩,(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z4950 u126 126)⟩,⟨⟨Z734,Z7227,Z734,Z734⟩,Z2028,Z3575,(R (R (R Z5192 u86 86) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5728 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z7466,Z1023,Z1023⟩,Z2598,(R Z4116 u126 126)⟩,⟨⟨Z333,Z6899,Z333,Z333⟩,⟨Z1349,Z7685,Z1349,Z1349⟩,Z2892,(R (R Z4510 u102 102) u127 127)⟩,⟨⟨(R u68 Z581 68),Z7110,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1834 4),Z3375,(R (R Z5034 u109 109) u126 126)⟩,⟨⟨Z751,(R Z7277 u64 64),Z751,Z751⟩,(R Z2079 u102 102),Z3635,(R (R Z5326 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5834 u109 109) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R Z7513 u31 31),Z1158,Z1158⟩,(R u124 Z2707 124),(R Z4176 u86 86)⟩,⟨⟨(R u68 Z371 68),(R Z6937 u31 31),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1475,(R Z7731 u64 64),Z1475,Z1475⟩,Z2911,(R (R Z4616 u107 107) u126 126)⟩,⟨⟨(R u78 Z681 78),(R (R Z7144 u31 31) u64 64),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u53 Z1879 53),Z3427,(R (R Z5086 u86 86) u126 126)⟩,⟨⟨(R u65 Z843 65),(R Z7331 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u48 Z2247 48),Z3733,(R (R (R Z5446 u91 91) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6749,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1184 32),Z7576,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u117 Z2745 117),(R Z4296 u115 115)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z6999 u30 30),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z7762 u30 30) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u124 Z3095 124),(R Z4692 u127 127)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z7186,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,Z2004,Z3527,(R (R Z5134 u86 86) u102 102)⟩,⟨⟨Z928,(R Z7397 u64 64),Z928,Z928⟩,(R u48 Z2408 48),Z3823,(R (R (R Z5501 u91 91) u115 115) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5672 u102 102) u107 107) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z7444 u30 30) u31 31),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u48 Z2472 48),Z3880⟩,⟨⟨Z303,(R (R Z6839 u30 30) u31 31),Z303,Z303⟩,⟨Z1288,(R Z7642 u64 64),Z1288,Z1288⟩,(R u53 Z2822 53),Z4398⟩,⟨⟨(R u4 Z551 4),Z7066,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1813 u107 107),Z7825,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3323,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨Z738,(R Z7237 u64 64),Z738,Z738⟩,Z2033,Z3589,(R (R Z5257 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5792 u107 107) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R Z7473 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2607 u113 113) u122 122),(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R u4 Z340 4),(R Z6908 u31 31),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1395 32),(R Z7691 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2898,(R Z4524 u109 109)⟩,⟨⟨(R u68 Z589 68),Z7126,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1848 68),Z3384,(R (R Z5049 u115 115) u126 126)⟩,⟨⟨Z757,(R Z7286 u64 64),Z757,Z757⟩,(R u57 Z2095 57),Z3647,(R (R Z5361 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5871 u126 126) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R Z7526 u30 30),Z1164,Z1164⟩,(R u53 Z2721 53),(R (R Z4188 u86 86) u127 127)⟩,⟨⟨(R u68 Z378 68),Z6943,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1497 u125 125),(R (R Z7738 u30 30) u31 31),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u57 Z2926 57),(R Z4628 u109 109)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z7160,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,(R u117 Z1909 117),Z3445,(R (R (R Z5094 u86 86) u91 91) u109 109)⟩,⟨⟨Z882,Z7351,Z882,Z882⟩,(R Z2316 u46 46),Z3739,(R (R Z5459 u91 91) u115 115)⟩⟩,⟨⟨⟨Z175,Z6776,Z175,Z175⟩,⟨(R u32 Z1196 32),(R (R Z7588 u30 30) u31 31),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u53 Z2755 53),(R Z4311 u127 127)⟩,⟨⟨(R u78 Z478 78),(R (R Z7008 u31 31) u64 64),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1692 65),(R (R Z7775 u31 31) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u124 (R Z3104 u122 122) 124),(R (R Z4708 u115 115) u127 127)⟩,⟨⟨Z707,Z7191,Z707,Z707⟩,Z2010,Z3534,(R (R (R Z5157 u86 86) u107 107) u109 109)⟩,⟨⟨Z941,Z7409,Z941,Z941⟩,Z2412,Z3830,(R (R Z5527 u102 102) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z7452 u30 30) u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3884⟩,⟨⟨Z316,(R Z6854 u31 31),Z316,Z316⟩,⟨Z1325,(R Z7657 u31 31),Z1325,Z1325⟩,Z2859,(R Z4491 u102 102)⟩,⟨⟨(R u4 Z560 4),Z7076,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7835,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3341,(R (R Z4993 u102 102) u107 107)⟩,⟨⟨Z743,(R Z7254 u30 30),Z743,Z743⟩,(R u48 Z2044 48),Z3596,(R (R Z5287 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5809 u107 107) u115 115) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z7478 u64 64),Z1088,Z1088⟩,Z2623,(R (R Z4144 u86 86) u102 102)⟩,⟨⟨(R u4 Z347 4),(R Z6916 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u124 Z1435 124),(R (R Z7696 u30 30) u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2903,Z4540⟩,⟨⟨Z615,(R Z7132 u30 30),Z615,Z615⟩,(R u68 Z1857 68),Z3413,(R (R Z5061 u86 86) u102 102)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z7295,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3690,(R (R Z5382 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6730 u64 64),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1175,(R Z7545 u64 64),Z1175,Z1175⟩,(R u53 Z2729 53),Z4240⟩,⟨⟨(R u1 Z392 1),(R Z6961 u30 30),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z7747 u30 30) u64 64),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,(R u57 Z2953 57),(R (R Z4642 u109 109) u126 126)⟩,⟨⟨(R u78 Z689 78),Z7170,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1931,Z3467,(R (R Z5103 u86 86) u102 102)⟩,⟨⟨Z894,(R (R Z7361 u30 30) u64 64),Z894,Z894⟩,Z2321,Z3759,(R (R (R Z5480 u91 91) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6782,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1215,(R (R Z7596 u30 30) u64 64),Z1215,Z1215⟩,(R u53 Z2760 53),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z493,Z7024,Z493,Z493⟩,⟨(R Z1734 u42 42),(R Z7784 u31 31),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4730 u126 126) u127 127)⟩,⟨⟨Z714,Z7197,Z714,Z714⟩,Z2016,Z3543,(R (R (R Z5167 u86 86) u109 109) u115 115)⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z7420,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2416,Z3841,(R (R Z5554 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5707 u102 102) u126 126) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z7460 u31 31) u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2576,Z4060⟩,⟨⟨Z328,(R Z6873 u64 64),Z328,Z328⟩,⟨(R (R Z1337 u89 89) u122 122),Z7675,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R Z2883 u64 64),(R Z4499 u102 102)⟩,⟨⟨(R u4 Z566 4),Z7093,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1827 4),(R Z7847 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3355,(R Z5011 u127 127)⟩,⟨⟨Z747,(R Z7263 u31 31),Z747,Z747⟩,Z2062,Z3616,(R Z5308 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5816 u107 107) u126 126) u127 127),Z88,Z88⟩,⟨Z1135,(R Z7487 u64 64),Z1135,Z1135⟩,(R Z2692 u60 60),(R (R Z4160 u86 86) u109 109)⟩,⟨⟨(R u68 Z361 68),(R Z6931 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z7709,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2907,(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u78 Z628 78),(R Z7138 u31 31),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u68 Z1863 68),Z3420,(R (R Z5076 u86 86) u102 102)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7304,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z2207,Z3725,(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6743,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R Z7566 u64 64),Z1179,Z1179⟩,(R u117 Z2737 117),Z4260⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z6990,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z7756 u30 30),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u124 (R u123 Z3085 123) 124),(R Z4674 u115 115)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z7176,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,Z1982,Z3498,(R (R Z5127 u86 86) u102 102)⟩,⟨⟨(R Z913 u86 86),(R Z7376 u64 64),(R Z913 u86 86),(R Z913 u86 86)⟩,(R u48 Z2404 48),Z3780,(R (R (R Z5486 u91 91) u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6792 u64 64),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1232 u86 86) u96 96),Z7615,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u117 Z2780 117),(R Z4354 u91 91)⟩,⟨⟨Z515,(R Z7036 u64 64),Z515,Z515⟩,⟨(R u106 Z1746 106),(R (R Z7795 u31 31) u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4919 u86 86) u126 126)⟩,⟨⟨Z723,Z7212,Z723,Z723⟩,Z2024,Z3563,(R (R Z5181 u86 86) u126 126)⟩,⟨⟨(R u4 Z976 4),Z7428,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2420,Z3868,(R Z5562 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5582 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),Z7441,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u48 Z2459 48),Z3877⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z6836,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R u57 Z1248 57),Z7625,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2819 53),(R Z4376 u102 102)⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z7051,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1787,Z7820,Z1787,Z1787⟩,(R (R Z3237 u31 31) u59 59),(R Z4951 u127 127)⟩,⟨⟨Z735,(R Z7228 u30 30),Z735,Z735⟩,Z2029,Z3577,(R (R Z5249 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5731 u109 109) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z7467 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2599,(R Z4118 u127 127)⟩,⟨⟨Z334,(R Z6900 u64 64),Z334,Z334⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z7686 u64 64),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,Z2893,(R (R Z4511 u102 102) u127 127)⟩,⟨⟨(R u68 Z583 68),Z7112,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1836 4),Z3376,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z752,Z7280,Z752,Z752⟩,(R (R Z2080 u102 102) u112 112),Z3637,(R (R Z5354 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5837 u109 109) u126 126) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,Z7519,Z1160,Z1160⟩,(R u124 Z2709 124),(R (R Z4184 u86 86) u126 126)⟩,⟨⟨(R u68 Z372 68),Z6939,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1476,(R (R Z7733 u30 30) u31 31),Z1476,Z1476⟩,(R u57 Z2916 57),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z7151 u64 64),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,(R u53 Z1885 53),Z3428,(R (R Z5087 u86 86) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7333 u30 30),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2266 u42 42) u60 60),Z3735,(R (R (R Z5449 u91 91) u102 102) u115 115)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6755 u31 31),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1186,(R Z7577 u64 64),Z1186,Z1186⟩,(R u117 Z2751 117),Z4300⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z7000 u30 30) u64 64),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1659,(R Z7766 u30 30),Z1659,Z1659⟩,(R u124 Z3096 124),(R Z4694 u115 115)⟩,⟨⟨(R u78 Z699 78),(R Z7187 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,Z2005,Z3528,(R (R (R Z5136 u86 86) u102 102) u126 126)⟩,⟨⟨Z935,Z7398,Z935,Z935⟩,(R u48 Z2409 48),Z3826,(R (R Z5504 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5678 u102 102) u107 107) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z7448 u30 30),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R u48 (R Z2475 u46 46) 48) u64 64),Z3881⟩,⟨⟨Z304,(R Z6845 u30 30),Z304,Z304⟩,⟨Z1302,(R (R Z7643 u30 30) u31 31),Z1302,Z1302⟩,(R u117 Z2835 117),(R Z4416 u126 126)⟩,⟨⟨(R u4 Z554 4),(R Z7067 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1814 u115 115),(R Z7826 u64 64),(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z3331,(R Z4970 u107 107)⟩,⟨⟨Z739,(R (R Z7248 u30 30) u31 31),Z739,Z739⟩,(R u48 Z2038 48),Z3591,(R (R Z5277 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5794 u107 107) u109 109) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),Z7474,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2608 u113 113) u122 122),(R Z4136 u86 86)⟩,⟨⟨(R u4 Z341 4),Z6910,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1399 32),(R Z7692 u30 30),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2899,Z4532⟩,⟨⟨(R u68 Z590 68),(R Z7127 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1851 68),Z3385,(R (R Z5050 u115 115) u127 127)⟩,⟨⟨Z758,Z7290,Z758,Z758⟩,(R u110 (R u106 Z2173 106) 110),Z3651,(R (R Z5362 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z6567 u30 30) u64 64),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1165,(R Z7528 u30 30),Z1165,Z1165⟩,(R u53 Z2724 53),Z4200⟩,⟨⟨(R u68 Z379 68),Z6944,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z7739 u30 30) u31 31),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u57 Z2928 57),(R (R Z4632 u109 109) u115 115)⟩,⟨⟨(R u78 Z686 78),(R Z7162 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u117 Z1913 117),Z3446,(R (R Z5096 u86 86) u91 91)⟩,⟨⟨Z885,(R Z7352 u64 64),Z885,Z885⟩,(R Z2318 u46 46),Z3741,(R (R Z5462 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6778 u64 64),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1197 32),(R Z7592 u30 30),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u53 Z2756 53),(R Z4316 u91 91)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z7015 u64 64),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u65 Z1698 65),(R Z7779 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4714 u126 126)⟩,⟨⟨Z709,(R Z7192 u30 30),Z709,Z709⟩,Z2012,Z3538,(R (R (R Z5163 u86 86) u107 107) u126 126)⟩,⟨⟨(R Z964 u91 91),(R Z7410 u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2413,Z3831,(R (R Z5530 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5686 u102 102) u109 109) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z7455 u31 31),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u57 (R u53 Z2512 53) 57),Z3885⟩,⟨⟨Z317,(R (R Z6855 u31 31) u64 64),Z317,Z317⟩,⟨Z1326,(R (R Z7659 u31 31) u64 64),Z1326,Z1326⟩,Z2878,(R Z4492 u102 102)⟩,⟨⟨(R u4 Z561 4),Z7077,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1818,(R Z7836 u64 64),Z1818,Z1818⟩,Z3351,(R (R Z5000 u102 102) u126 126)⟩,⟨⟨Z744,(R Z7255 u30 30),Z744,Z744⟩,(R u48 Z2045 48),Z3613,(R Z5288 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),Z7481,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2639 u59 59),(R Z4148 u86 86)⟩,⟨⟨(R u4 Z351 4),Z6917,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u124 Z1436 124),(R Z7702 u31 31),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2904,(R Z4548 u126 126)⟩,⟨⟨Z618,(R Z7134 u30 30),Z618,Z618⟩,(R u68 Z1859 68),Z3415,(R (R Z5065 u86 86) u109 109)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z7297 u30 30),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,Z2194,Z3691,(R (R Z5389 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6733,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,(R Z7556 u64 64),Z1176,Z1176⟩,(R u53 Z2731 53),(R Z4248 u126 126)⟩,⟨⟨(R u1 Z398 1),(R Z6970 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1593,(R Z7749 u30 30),Z1593,Z1593⟩,(R u57 Z2955 57),(R (R Z4644 u109 109) u126 126)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z7171 u64 64),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,Z1937,Z3488,(R Z5109 u86 86)⟩,⟨⟨Z899,(R Z7367 u31 31),Z899,Z899⟩,Z2401,Z3762,(R (R Z5482 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1218,(R Z7602 u31 31),Z1218,Z1218⟩,(R u53 Z2761 53),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z505,(R Z7026 u64 64),Z505,Z505⟩,⟨Z1735,(R (R Z7786 u31 31) u64 64),Z1735,Z1735⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z716,Z7199,Z716,Z716⟩,Z2020,Z3546,(R (R Z5168 u86 86) u109 109)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z7422 u64 64),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,Z2417,Z3854,(R (R Z5557 u107 107) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5717 u107 107) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z7461,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2581,(R Z4088 u107 107)⟩,⟨⟨Z329,(R Z6877 u64 64),Z329,Z329⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z7677 u64 64),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R Z2884 u64 64),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u68 Z574 68),(R Z7094 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1828 4),(R Z7852 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3357,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z748,(R (R Z7264 u31 31) u64 64),Z748,Z748⟩,Z2066,Z3617,(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5826 u109 109) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1151 u31 31),(R Z7488 u64 64),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u124 Z2703 124),(R Z4166 u86 86)⟩,⟨⟨(R u68 Z365 68),Z6933,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z7717 u64 64),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2908,(R Z4606 u107 107)⟩,⟨⟨(R u78 Z631 78),(R Z7139 u31 31),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1864 68),Z3422,(R (R Z5079 u86 86) u107 107)⟩,⟨⟨Z811,Z7305,Z811,Z811⟩,(R Z2210 u59 59),Z3726,(R Z5413 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6746,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1180,Z7567,Z1180,Z1180⟩,(R u117 Z2740 117),(R Z4284 u109 109)⟩,⟨⟨(R Z461 u14 14),(R Z6991 u64 64),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1623 32),(R (R Z7758 u30 30) u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u124 (R u123 Z3086 123) 124),Z4678⟩,⟨⟨(R u78 Z695 78),(R Z7178 u30 30),(R u78 Z695 78),(R u78 Z695 78)⟩,Z1984,Z3501,(R (R (R Z5129 u86 86) u102 102) u107 107)⟩,⟨⟨(R Z916 u86 86),(R Z7387 u64 64),(R Z916 u86 86),(R Z916 u86 86)⟩,(R u48 Z2405 48),Z3787,(R (R (R Z5487 u91 91) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6816,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1233 u96 96),(R Z7617 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u53 Z2807 53),(R Z4356 u91 91)⟩,⟨⟨Z517,Z7038,Z517,Z517⟩,⟨(R u106 Z1752 106),(R (R Z7796 u31 31) u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4920 u86 86) u127 127)⟩,⟨⟨(R Z728 u31 31),Z7220,(R Z728 u31 31),(R Z728 u31 31)⟩,Z2025,Z3566,(R (R Z5182 u86 86) u127 127)⟩,⟨⟨(R u4 Z978 4),Z7431,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),Z3873,(R (R Z5564 u109 109) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17865 ok17865)
