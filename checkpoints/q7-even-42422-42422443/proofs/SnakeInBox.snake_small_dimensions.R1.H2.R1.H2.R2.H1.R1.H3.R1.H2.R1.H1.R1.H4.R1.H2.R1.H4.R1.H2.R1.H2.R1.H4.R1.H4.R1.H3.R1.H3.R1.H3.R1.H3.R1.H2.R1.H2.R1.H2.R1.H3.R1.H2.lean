import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28219 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 810742499852582956) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 1135001672419541036) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1130491477735243802) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161873) (lf 8191210135125922136086) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403045515) (lf 1080962875541815348) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 8412535051706494795828) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 7969714092754625363980) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 8560081971703559094304) (lf 17114783927) (lf 17114783927))) (node (node (lf 98966248267908) (lf 1035940073407561804) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911276699) (lf 8855473083357955145782) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832836769) (lf 990879888481452046) (lf 14832836769) (lf 14832836769)) (node (lf 3522845) (lf 107756703416376) (lf 3522845) (lf 3522845))) (node (node (lf 6375858209) (lf 1144039658134208517) (lf 6375858209) (lf 6375858209)) (node (lf 98531217821732469624815622) (lf 1135032458745249876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 8191147083631627206676) (lf 909421) (lf 909421)) (lf 3342681))) (node (node (node (lf 1597603) (lf 1026915281966759980) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 8855473077860397006892) (lf 3959775267) (lf 3959775267)) (node (lf 1071978770662473870) (lf 1130511269615927332) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974965) (lf 720660606801412122) (lf 974965) (lf 974965))) (node (node (lf 918828891648401540) (lf 1026920777309929477) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 8855355988668131672116) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 8191147079233580695564) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 8191327234213792120864) (lf 1007675) (lf 1007675))) (node (node (lf 5972893719) (lf 119855827861588) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 8855401027962940342330) (lf 8389107757) (lf 8389107757)) (node (lf 59930430971941) (lf 120955809005582) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244337) (lf 120959567183932) (lf 3244337) (lf 3244337))) (node (node (lf 270361) (lf 1144046255673950320) (lf 270361) (lf 270361)) (node (lf 7047094345) (lf 9298239994716249522262) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 7305793440084505690132) (lf 1941675) (lf 1941675)) (lf 3359079))) (node (node (node (lf 1237127) (lf 112159112134702) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1144014369366392878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 7010402336126691033100) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7969786158045244817434) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 963872583764852794) (lf 10805715087) (lf 10805715087)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066907) (lf 6051198666989325418510) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457101795695841518534718) (lf 1044925280483246116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6107389979) (lf 1026938371845161046) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044470) (lf 9372026955618059157562) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003056068993060733092) (lf 990874391325884436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 999920078051590232) (lf 3473723) (lf 3473723))) (node (node (lf 95119098552483) (lf 8043591158634331406380) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758980291) (lf 9372026978707803340900) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 8191048005539336503318) (lf 8389501029) (lf 8389501029)) (lf 3408241))) (node (node (node (lf 1384581) (lf 138547525812270) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 1080981565829988398) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544182333624451366932) (lf 7010438364923710062604) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549861) (lf 990900780007997466) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403111059) (lf 1135009369739460666) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 9371783759039157452854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070935) (lf 990874390923231246) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 96761050234928) (lf 3260681) (lf 3260681))) (node (node (lf 4093911061) (lf 1035947767908483077) (lf 4093911061) (lf 4093911061)) (node (lf 55530505183301) (lf 9371927886321861476428) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 7969714097152671875092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 88858040197222780681601030) (lf 8043618180232095678508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531337228) (lf 124809334865934) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 8191102048734865047574) (lf 1957999) (lf 1957999)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 918828887084204037) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 8855401020266358947884) (lf 11342766245) (lf 11342766245)) (node (lf 14027382927) (lf 1022424877887946778) (lf 14027382927) (lf 14027382927)) (node (lf 111225344864161882050265136) (lf 8191246163922941165590) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624369291) (lf 1144013270325116980) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 7527109350565335220276) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 6493992581253686394892) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 936836688792485920) (lf 16577798361) (lf 16577798361))) (node (node (lf 5838921751) (lf 1080976068271767559) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 9372080996614564446262) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122060556402848) (lf 7010501416418004992014) (lf 122060556402848) (lf 122060556402848)) (node (lf 3195173) (lf 127550328635448) (lf 3195173) (lf 3195173))) (node (node (lf 4228079631) (lf 1080990363332509798) (lf 4228079631) (lf 4228079631)) (node (lf 15503777987) (lf 1144040757645852756) (lf 15503777987) (lf 15503777987)) (node (lf 909411) (lf 120956211626004) (lf 909411) (lf 909411)) (lf 3473755))) (node (node (node (lf 172037) (lf 1035922481221517356) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 9372080991117006307372) (lf 12550758563) (lf 12550758563)) (node (lf 1513271052884082704) (lf 124807723647036) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 974899) (lf 7674566195271317061658) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1080963973643681797) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 981883680853753908) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777865) (lf 120955674787852) (lf 1777865) (lf 1777865)) (node (lf 2056379) (lf 7010510435711887654948) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 126452763508820) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 8486484160886587736122) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598382910851810972958756) (lf 990900779202691086) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473717) (lf 120960775290940) (lf 3473717) (lf 3473717))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 8855464095949909688410) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 990906277163565076) (lf 1958059) (lf 1958059)) (lf 3539303))) (node (node (node (lf 204805) (lf 117653515911173) (lf 204805) (lf 204805)) (node (lf 95119232770189) (lf 1026922976333217838) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 5903624713299868942348) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 84666422329370) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1026922976333217797) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 9298185932829023305780) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 990873291411587086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1148555359906676926) (lf 792724797909237798) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 102264984453258) (lf 1080981565829988357) (lf 102264984453258) (lf 102264984453258)) (node (lf 12752126112) (lf 1026932871938080844) (lf 12752126112) (lf 12752126112)) (node (lf 108203214782563847118798918) (lf 6493947549655459119124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567)) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794251) (lf 9372081023002843512934) (lf 1794251) (lf 1794251)) (node (lf 8389500973) (lf 7231844335302459260950) (lf 8389500973) (lf 8389500973)) (lf 3391859))) (node (node (node (lf 1646737) (lf 837768495663366196) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1135026961187029038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486509076) (lf 990874390789013516) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 8560226083593100328986) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 112159112200268) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 9298077847537477845046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114587351) (lf 6493947546356924235790) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 891809487940714544) (lf 3244301) (lf 3244301))) (node (node (lf 1279055281669750796) (lf 1135026961791287386) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 97926681115941660810297348) (lf 9298239989218691383372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 6493992585651732906004) (lf 132506789404901) (lf 132506789404901)) (lf 3375445)) (node (node (lf 819747502366670982) (lf 9297996777246626889772) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301381) (lf 81370504724500) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 990888685111476246) (lf 8523735143) (lf 8523735143)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 94563637493765) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 8486484153190006341676) (lf 15637749925) (lf 15637749925)) (node (lf 14966907023) (lf 124805307662368) (lf 14966907023) (lf 14966907023)) (node (lf 132507057660081) (lf 990910675344359446) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5167521805) (lf 918834388602028086) (lf 5167521805) (lf 5167521805)) (node (lf 3959873587) (lf 8486340042399976734772) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 747674507984289804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16510779608) (lf 7674701306558673305632) (lf 16510779608) (lf 16510779608))) (node (node (lf 118209782161559) (lf 1144026463994478597) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 8486421110491804434490) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 792711603769704462) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 122060555403320) (lf 3375405) (lf 3375405))) (node (node (lf 6375530511) (lf 1135033558995271782) (lf 6375530511) (lf 6375530511)) (node (lf 4899528773) (lf 8412697199984778100822) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 972858889278554132) (lf 811083) (lf 811083)) (lf 3318163))) (node (node (node (lf 1220741) (lf 1135001673023848492) (lf 1220741) (lf 1220741)) (node (lf 24741897609229) (lf 981883680853491758) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712329) (lf 124809335308356) (lf 1712329) (lf 1712329)) (node (lf 2056437) (lf 738675005310926874) (lf 2056437) (lf 2056437))) (node (node (lf 5435957263) (lf 1135007169977434117) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 1144013269855010868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844703002698) (lf 8560145011103226118156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139104664527069) (lf 90163980468260) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14563877015) (lf 138547391594580) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 8486529196882861523002) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132901) (lf 990910674807488526) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 999920076306759742) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 1026915279751725100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 9298194960918998990938) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 999920073488187412) (lf 2056363) (lf 2056363)) (lf 3359083))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864622) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 1144016568389681198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 7010429357724455305228) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 882790193923850266) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 1035930177802911802) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 9371981916323250487348) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353229) (lf 6493929531958414721038) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 855775192826740774) (lf 3195139) (lf 3195139))) (node (node (lf 981886983751221386) (lf 1135024762163740677) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 1144026463994544204) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 7674539170375017906196) (lf 135805324288199) (lf 135805324288199)) (lf 3342661)) (node (node (lf 6641602578041397330052) (lf 7896026213243641315372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 8191075027137100775446) (lf 16175177933) (lf 16175177933)) (lf 3539315))) (node (node (node (lf 7379454317793767374980) (lf 98964972666932) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189365777) (lf 1080990361923141678) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 6493947545257412608012) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 6125057710773940551712) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704458261) (lf 963882479503720524) (lf 5704458261) (lf 5704458261)) (node (lf 1405154423310975000) (lf 1144014369366638646) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114587351) (lf 990876589946519566) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 999895880608219184) (lf 3293461) (lf 3293461))) (node (node (lf 2214813711) (lf 1035953265466703877) (lf 2214813711) (lf 2214813711)) (node (lf 1026930679425286276) (lf 1026938369496236116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 8191093040436098662420) (lf 15638257865) (lf 15638257865)) (lf 3490133)) (node (node (lf 1035927981061849222) (lf 8043699245025388494892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 124809334915092) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 936831191234314262) (lf 17114734831) (lf 17114734831)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 981879282806915077) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 8486529189186280128556) (lf 3959791659) (lf 3959791659)) (node (lf 999913480043151502) (lf 138003474546720) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8892402629997261095088) (lf 8560289131788860375062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 774698310208405636) (lf 963870384741597238) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 918833285667848244) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 8191102043237306908684) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 990900780410650656) (lf 2056315) (lf 2056315))) (node (node (lf 963870386017198214) (lf 117653516222469) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107771) (lf 1035930175722389562) (lf 8389107771) (lf 8389107771)) (node (lf 1859779) (lf 936826793187803150) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 999903577189630012) (lf 3522861) (lf 3522861))) (node (node (lf 10551960982613844508686) (lf 1135039056419192944) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5436416069) (lf 8855464093750886432854) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 7674701299961603538964) (lf 1958125) (lf 1958125)) (lf 3424613))) (node (node (node (lf 188423) (lf 1144008872412823596) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 837769590141796398) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948557) (lf 124809469722718) (lf 16174948557) (lf 16174948557)) (node (lf 2056439) (lf 792718200571035674) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 1144014369836744758) (lf 3288604689) (lf 3288604689)) (node (lf 134702322458773) (lf 9298122882434240004148) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825607806998102042) (lf 999920072951316492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105000063196) (lf 882795691481989156) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 972865490711134356) (lf 981902372551442437) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819325111) (lf 8855473085556978401338) (lf 12819325111) (lf 12819325111)) (node (lf 134705543946405) (lf 5903633724897170210836) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309881) (lf 8191327260602071187536) (lf 3309881) (lf 3309881))) (node (node (lf 29140078370853) (lf 6862999537914772619308) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 9372081016405773746266) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 693636810013884438) (lf 7584194661) (lf 7584194661)) (lf 3506539))) (node (node (node (lf 1384583) (lf 131950321729582) (lf 1384583) (lf 1384583)) (node (lf 1062944631225090188) (lf 1144026463994478638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369429) (lf 8191020978444014092300) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 999883785980313626) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 1080966174076698682) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 8043618185729653817398) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 7231799294908138962958) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 7231979452087373643814) (lf 3383707) (lf 3383707))) (node (node (lf 1812111373) (lf 1144031962157006934) (lf 1812111373) (lf 1812111373)) (node (lf 1613893) (lf 9298122895628379537484) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 6051252713483388846100) (lf 135805189808295) (lf 135805189808295)) (lf 3260743)) (node (node (lf 8412526040113757855876) (lf 9297978762848117375020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124497688531386436) (lf 1130511268005314572) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 747680005542428694) (lf 15906676909) (lf 15906676909)) (lf 3219847))) (node (node (node (lf 9597722763) (lf 1026919680013271092) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 1144052852273938478) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151174) (lf 8191048000041778364428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 792721499105919008) (lf 2023639) (lf 2023639))) (node (node (lf 810731505810817156) (lf 1026932871938015237) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 8855419040162426601526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967054545) (lf 7010483402019495477262) (lf 14967054545) (lf 14967054545)) (node (lf 3277079) (lf 999920075367235632) (lf 3277079) (lf 3277079))) (node (node (lf 4228128791) (lf 1080989262411497479) (lf 4228128791) (lf 4228128791)) (node (lf 56630687899719) (lf 1026940568519524436) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241449) (lf 990883187419037716) (lf 15638241449) (lf 15638241449)) (lf 3473751)) (node (node (lf 3825541159) (lf 9371864818334892130348) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 138003474464790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2089199) (lf 936831191234347030) (lf 2089199) (lf 2089199)) (lf 9060384773))))) (node (node (node (node (node (lf 548875) (lf 819749699107340332) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 1144008871808499756) (lf 3825606697) (lf 3825606697)) (node (lf 14027415751) (lf 84669039607834) (lf 14027415751) (lf 14027415751)) (node (lf 7584161841) (lf 990899680227917846) (lf 7584161841) (lf 7584161841))) (node (node (lf 11476787339) (lf 1135006071070359604) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 8855256909476329340980) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 990879888347234316) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 87964957212704) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1035940073541779532) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 9371981917422762115126) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832771233) (lf 8191075022739054264334) (lf 14832771233) (lf 14832771233)) (node (lf 3408159) (lf 114354578489400) (lf 3408159) (lf 3408159))) (node (node (lf 1812127759) (lf 1144039658604183652) (lf 1812127759) (lf 1812127759)) (node (lf 12027736550504451858438) (lf 1144039658134208596) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 893027) (lf 8560081965106489327636) (lf 893027) (lf 893027)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751708679) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 9371981911925203976236) (lf 3959775243) (lf 3959775243)) (node (lf 1712209) (lf 96763667513392) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 7010483408616565243930) (lf 958547) (lf 958547))) (node (node (lf 1171471) (lf 1026920779524898870) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298077846437966217268) (lf 1482805) (lf 1482805)) (node (lf 1777879) (lf 8560081960708442816524) (lf 1777879) (lf 1777879)) (node (lf 2072827) (lf 999920074293493792) (lf 2072827) (lf 2072827))) (node (node (lf 2214797333) (lf 125351037140997) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 9298122885732774887482) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 999877188910546958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 120960238354492) (lf 3309873) (lf 3309873))) (node (node (lf 270353) (lf 1144046255204073479) (lf 270353) (lf 270353)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 990899680093700116) (lf 1958115) (lf 1958115)) (lf 3408231))) (node (node (node (lf 1368199) (lf 112159246352430) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 918836583665713198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 990869992742436876) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 990888685379911706) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 963872583899070522) (lf 11879456911) (lf 11879456911)) (node (lf 1098977826827436180) (lf 9298140896832749518900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 666610814203101198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443678942) (lf 990906278237306916) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6107389979) (lf 1035945568885194757) (lf 6107389979) (lf 6107389979)) (node (lf 12819243169) (lf 9372080998813587701818) (lf 12819243169) (lf 12819243169)) (node (lf 9003074083391570215076) (lf 8191029990041315360788) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491)) (node (node (lf 99517413499043) (lf 8412526040109193527340) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698520779) (lf 9372081021903331885156) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 720658407509721110) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 1646725) (lf 139646432821253) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 1144031961552699438) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308436063486623764) (lf 7231799293808627335180) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 7969930273233320935450) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013723795) (lf 1144016568389681157) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 918834385179476022) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827035) (lf 8191029986742780477454) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 120958090674224) (lf 3293449) (lf 3293449))) (node (node (lf 4093911053) (lf 1080983764853276677) (lf 4093911053) (lf 4093911053)) (node (lf 55531042054213) (lf 8855464088253328293964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 990879888884105236) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 100616656707747) (lf 8412553061706957799468) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082829) (lf 138003474399246) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 792716001816215574) (lf 7584211047) (lf 7584211047)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 918828890909671468) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 9298122878036193493036) (lf 11879653543) (lf 11879653543)) (node (lf 16040845521) (lf 124809334964250) (lf 16040845521) (lf 16040845521)) (node (lf 132507192074417) (lf 990906277297782806) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155085) (lf 1144013269854748679) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 837768492375031860) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 738667308729532428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 120957016965152) (lf 16443580633) (lf 16443580633))) (node (node (lf 84023517546404981246148614) (lf 1135019264605519877) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 918836584202731578) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122060556337312) (lf 8191093037137563779086) (lf 122060556337312) (lf 122060556337312)) (node (lf 3260709) (lf 120959030247480) (lf 3260709) (lf 3260709))) (node (node (lf 6375563279) (lf 1080990361923141639) (lf 6375563279) (lf 6375563279)) (node (lf 15503909063) (lf 1135039055815114836) (lf 15503909063) (lf 15503909063)) (node (lf 1007727) (lf 1044916484390191124) (lf 1007727) (lf 1007727)) (lf 3490139))) (node (node (node (lf 303109) (lf 1035922481355735084) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 819754091852234798) (lf 12550758539) (lf 12550758539)) (node (lf 1513271052884049936) (lf 16846127164) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 679987) (lf 7969714100451206758426) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 1080963975053443126) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 1026919677798547508) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777817) (lf 999876089398919180) (lf 1777817) (lf 1777817)) (node (lf 2072701) (lf 7231871364596804927524) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 131948912214021) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 8855419042361449857082) (lf 4228341807) (lf 4228341807)) (node (lf 107598678058756990325784612) (lf 7969930266636251168782) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 999917870841004092) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 1144052852877934716) (lf 2885984291) (lf 2885984291)) (node (lf 15638012103) (lf 9298185953719744233562) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 8191291198819703324692) (lf 1859787) (lf 1859787)) (lf 3178857))) (node (node (node (lf 335877) (lf 117656670355502) (lf 335877) (lf 335877)) (node (lf 97318390243469) (lf 1035930175722176558) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 936833390257569818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 9371972909123995729972) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 8191020979543525720078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9408965512754617893054) (lf 990888686185218086) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119857170497674) (lf 1080981567239487574) (lf 119857170497674) (lf 119857170497674)) (node (lf 12752126112) (lf 1035940071327039564) (lf 12752126112) (lf 12752126112)) (node (lf 108203214782563847118798886) (lf 693635710233821204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178821)) (node (node (lf 125905692598437) (lf 6863008545114027376684) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663115) (lf 9372081028500401651824) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 7305631311597431685142) (lf 7315497005) (lf 7315497005)) (lf 3424627))) (node (node (node (lf 1384601) (lf 918833285130780677) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 1144034160575987758) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 8191029985643268849676) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 990910675612794906) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 112159246417996) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 9371864823832450269238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2089183) (lf 693632411967373326) (lf 2089183) (lf 2089183)) (node (lf 3178773) (lf 936845484885508144) (lf 3178773) (lf 3178773))) (node (node (lf 1279055281267048460) (lf 1135026961925505114) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 97926681115943860034904068) (lf 9372026965513663807564) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 738671706776043540) (lf 15638257893) (lf 15638257893)) (lf 3391829)) (node (node (lf 1035920284480454790) (lf 9371783753541599313964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 124804502355988) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 8191147084731138834454) (lf 7449927727) (lf 7449927727)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 94566926155820) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 8855419034664868462636) (lf 15637815465) (lf 15637815465)) (node (lf 16040648847) (lf 1130507970812559392) (lf 16040648847) (lf 16040648847)) (node (lf 132506789224625) (lf 8191327228716233981974) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5167751181) (lf 100061195714565) (lf 5167751181) (lf 5167751181)) (node (lf 12282405043) (lf 8855274923874838855732) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 7010510422517748121612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135256306680024) (lf 990896382364074016) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 118209782145171) (lf 1144026464464650316) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570860085) (lf 8855355991966666555450) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 7010555459613533536270) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 891817184522125372) (lf 3391789) (lf 3391789))) (node (node (lf 6375858199) (lf 1144040757645852677) (lf 6375858199) (lf 6375858199)) (node (lf 5436416071) (lf 8855419057754612645974) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 120956211658772) (lf 811051) (lf 811051)) (lf 3514795))) (node (node (node (lf 1351813) (lf 1135001673158066220) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 1080962874132037678) (lf 33538393350181) (lf 33538393350181)) (node (lf 1974481) (lf 1022439174357893188) (lf 1974481) (lf 1974481)) (node (lf 2007267) (lf 8191093043734633545754) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 1135007170581987382) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 8043744285419708792884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696389844703002650) (lf 8191291194421656813580) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1139548161054703836) (lf 936838887815708708) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805780629) (lf 139646433132549) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 8855464078357723643962) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644037) (lf 8191327224318187470862) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178809) (lf 999920076709412932) (lf 3178809) (lf 3178809))) (node (node (lf 1351717) (lf 1080958476085477420) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 9371981937213971415130) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1044956069761974292) (lf 1663147) (lf 1663147)) (lf 3391851))) (node (node (node (lf 1106053) (lf 125353386082350) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907620) (lf 112155823800366) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 936833390257602586) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1035930175722176519) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 9298239976024551850036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944780) (lf 675618013189423118) (lf 138553297944780) (lf 138553297944780)) (node (lf 3416479) (lf 882796790993616934) (lf 3416479) (lf 3416479))) (node (node (lf 2214813717) (lf 1135024762768031830) (lf 2214813717) (lf 2214813717)) (node (lf 13356277955) (lf 8412679180088710447180) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7969687075554907602964) (lf 135805324288167) (lf 135805324288167)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 8043600165833586163756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 1022405085738827788) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 6125057705276382412822) (lf 16175177901) (lf 16175177901)) (lf 3252619))) (node (node (node (lf 1006739467) (lf 981883680853491717) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 1135033558256893998) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641470487) (lf 693631312455745548) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 738678303577374752) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 981896874993221637) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 8855401025763917086774) (lf 1531963) (lf 1531963)) (node (lf 14967087321) (lf 8191048001141289992206) (lf 14967087321) (lf 14967087321)) (node (lf 3326229) (lf 1044931877553012784) (lf 3326229) (lf 3326229))) (node (node (lf 4228128795) (lf 1035953267547095140) (lf 4228128795) (lf 4228128795)) (node (lf 1026932878448541828) (lf 1080981565829988436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257833) (lf 747678906030800916) (lf 15638257833) (lf 15638257833)) (lf 3359063)) (node (node (lf 1384489) (lf 8412634126500250615852) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1022407285433204758) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974511) (lf 120956345843734) (lf 1974511) (lf 1974511)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 981879285692973100) (lf 1597579) (lf 1597579)) (node (lf 3154468899) (lf 8855464070661142249516) (lf 3154468899) (lf 3154468899)) (node (lf 1071971074081079438) (lf 999887084851019808) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1085498367919390896) (lf 6051252716781923729434) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 918813498284261508) (lf 981884780365135877) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550856883) (lf 7896125296833490157620) (lf 12550856883) (lf 12550856883)) (node (lf 12691760790363645214744) (lf 792710504258076684) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1024123) (lf 990906277968871456) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 117656804573268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 1080966172667183162) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 999877188910514190) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 1044939574134423612) (lf 3408175) (lf 3408175))) (node (node (lf 10551960982613844475918) (lf 1135039055815114759) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5973286981) (lf 9298185951520720978006) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 990896381558767636) (lf 1941731) (lf 1941731)) (lf 3457381))) (node (node (node (lf 319495) (lf 98964972404782) (lf 319495) (lf 319495)) (node (lf 90671650296583557193433100) (lf 1026920777309929518) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432081) (lf 138003609256030) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 792718200839471130) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 918836587491065914) (lf 5436088337) (lf 5436088337)) (node (lf 99517749035156) (lf 9371909858729212428340) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610379350171) (lf 5534689832924518449166) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089087) (lf 936838887815741476) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 981902375571374166) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 9298194943326812946490) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 675621311992741908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 999920077514719312) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8855473108646722584676) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 7010456384819777716246) (lf 8389533805) (lf 8389533805)) (lf 3539307))) (node (node (node (lf 1646727) (lf 131948911902727) (lf 1646727) (lf 1646727)) (node (lf 1062946280693858444) (lf 131948912214062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 5682272791614206427148) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072821) (lf 990896381961420826) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 1080966172666970119) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 8486340043499488362550) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604059) (lf 7305586271203111387150) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 990896382766727206) (lf 3178761) (lf 3178761))) (node (node (lf 4093861909) (lf 1026940568519524357) (lf 4093861909) (lf 4093861909)) (node (lf 55530505150531) (lf 9371909871923351961676) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394310) (lf 720657307998093332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375437)) (node (node (lf 1368103) (lf 9371765739143089799212) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 124809334849548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484301) (lf 7231871356900223533078) (lf 16980484301) (lf 16980484301)) (lf 3375485))) (node (node (node (lf 10403029131) (lf 1035926877187244037) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 7527091336166825705524) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 6493974566855176880140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023607) (lf 792721499374354464) (lf 2023607) (lf 2023607))) (node (node (lf 83572884127876) (lf 1026932874152804428) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 9298140897932261146678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967054497) (lf 7231844330904412749838) (lf 14967054497) (lf 14967054497)) (node (lf 3375389) (lf 1044956071641022512) (lf 3375389) (lf 3375389))) (node (node (lf 6375612439) (lf 1135032458745249797) (lf 6375612439) (lf 6375612439)) (node (lf 56630687883331) (lf 1080983764853276756) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175145161) (lf 792714902304587796) (lf 16175145161) (lf 16175145161)) (lf 3211609)) (node (node (lf 7046766631) (lf 981879282807242796) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 999881587292880918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 120956345876502) (lf 1974385) (lf 1974385)) (lf 119855827861509))))) (node (node (node (node (node (lf 548899) (lf 819749699241558060) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 8043744281021662281772) (lf 7046832169) (lf 7046832169)) (node (lf 14966989003) (lf 124804905009178) (lf 14966989003) (lf 14966989003)) (node (lf 62129454063665) (lf 8191237156723686408214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 1135006071204577332) (lf 13624270987) (lf 13624270987)) (node (lf 1080961228892078224) (lf 9297978767246163886132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 8191075021639542636556) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 999887084515164192) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 1080976068271767557) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 9298239977124063477814) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564335777) (lf 6125057700878335901710) (lf 14564335777) (lf 14564335777)) (node (lf 3490079) (lf 14764441656) (lf 3490079) (lf 3490079))) (node (node (lf 4228079639) (lf 1144039658738401380) (lf 4228079639) (lf 4228079639)) (node (lf 14430052551) (lf 1080990361923141716) (lf 14430052551) (lf 14430052551)) (node (lf 893003) (lf 81367887446036) (lf 893003) (lf 893003)) (lf 3391835))) (node (node (node (lf 1089541) (lf 1026915282100977708) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 9298239971626505338924) (lf 11611234467) (lf 11611234467)) (node (lf 1513271052884082760) (lf 124806381404208) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 958515) (lf 7231844337501482516506) (lf 958515) (lf 958515))) (node (node (lf 3154255887) (lf 1026920779659116598) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834789) (lf 9371864822732938641460) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384969) (lf 882782497342455820) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 1044956070567280672) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 125353251864660) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 9371909862027747311674) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 990896381156114446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 999913472794427452) (lf 3375413) (lf 3375413))) (node (node (lf 1319065) (lf 1144046255808168048) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 9372081014206750490710) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 8191237155624174780436) (lf 2056431) (lf 2056431)) (lf 3424615))) (node (node (node (lf 1630343) (lf 5637521413) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 102260219002926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8191147086930162090010) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 981886979388424197) (lf 14026940559) (lf 14026940559)) (node (lf 134152566636692) (lf 9371927873127721943092) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956933029675162) (lf 7010429358823966933006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443678910) (lf 999920074561929252) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120409073868947) (lf 1035945570965700694) (lf 120409073868947) (lf 120409073868947)) (node (lf 1556656) (lf 963882476215369804) (lf 1556656) (lf 1556656)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 125905692565667) (lf 8855247897879028072492) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 9298240003512342544486) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 720658407778156566) (lf 7315693613) (lf 7315693613)) (lf 3539313))) (node (node (node (lf 1253521) (lf 139646903238702) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 1026940568519524398) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974708232082422267924) (lf 7305586270103599759372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 990906277566218266) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 1144016568860000314) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 7896125297933001785398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17114587355) (lf 5903651735997144842254) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 855780690384879664) (lf 3326217) (lf 3326217))) (node (node (lf 4093812749) (lf 1080983766262743130) (lf 4093812749) (lf 4093812749)) (node (lf 55531042086981) (lf 9371972922318135263308) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 8191075026037589147668) (lf 62129454243941) (lf 62129454243941)) (lf 3244369)) (node (node (lf 127005875314855) (lf 8486340038001930223660) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 675621314609987604) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 7010555464011580047382) (lf 8523751535) (lf 8523751535)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 918828887084204039) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 9371909854331165917228) (lf 15637749927) (lf 15637749927)) (node (lf 14966988943) (lf 138003474497562) (lf 14966988943) (lf 14966988943)) (node (lf 132507057856721) (lf 8191291199919214952470) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5167489035) (lf 837769595174993974) (lf 5167489035) (lf 5167489035)) (node (lf 3557187619) (lf 8043618184630142189620) (lf 3557187619) (lf 3557187619)) (node (lf 8191327264458147414166) (lf 7674584201973245181964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135256306680024) (lf 999887084515196960) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 100615582834835) (lf 1135019265209892940) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227823600260169882) (lf 7896125300132025040954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122060287901856) (lf 747675607495917582) (lf 122060287901856) (lf 122060287901856)) (node (lf 3309861) (lf 120960238354488) (lf 3309861) (lf 3309861))) (node (node (lf 6375858203) (lf 1135033558256893957) (lf 6375858203) (lf 6375858203)) (node (lf 8486466154191170060422) (lf 1144046255204073556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 882786895388966932) (lf 909387) (lf 909387)) (lf 3539291))) (node (node (node (lf 565253) (lf 1080958477495304236) (lf 565253) (lf 565253)) (node (lf 837764100167843978) (lf 837768490630152238) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712333) (lf 138003608223804) (lf 1712333) (lf 1712333)) (node (lf 111830139851395718072385586) (lf 990879889286758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731791) (lf 1080963973643681799) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 1080962874132299828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 7674701295563557027852) (lf 1794139) (lf 1794139)) (node (lf 8389566525) (lf 792723698397610020) (lf 8389566525) (lf 8389566525))) (node (node (lf 10268893333) (lf 131950321729620) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705583) (lf 9298140900131284402234) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 8191291195521168441358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 122060555403324) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 810742494416715820) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 9371972930014716657754) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 8560226080294565445652) (lf 1859755) (lf 1859755)) (lf 3309929))) (node (node (node (lf 598021) (lf 119852807602181) (lf 598021) (lf 598021)) (node (lf 130304007577741) (lf 1080966172666970158) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 6493920523659648335884) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 120956614279194) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 1026922978682372154) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 8855473082258443518004) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 5682272792713718054926) (lf 14832853197) (lf 14832853197)) (node (lf 8523849841) (lf 91263492096038) (lf 8523849841) (lf 8523849841))) (node (node (lf 119859250946194) (lf 1080981565829988359) (lf 119859250946194) (lf 119859250946194)) (node (lf 1441952) (lf 1080976068271833164) (lf 1441952) (lf 1441952)) (node (lf 108203214782563297027211302) (lf 693635710502256660) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195205)) (node (node (lf 125906229469349) (lf 7527091331768779194412) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698504387) (lf 666609717308719116) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 7969714098252183502870) (lf 16175177957) (lf 16175177957)) (lf 3473779))) (node (node (node (lf 1646745) (lf 918833288956182580) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 1080989262411497518) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775721031) (lf 5903651734897633214476) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 8191327230915257237530) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556941843) (lf 963882476215304197) (lf 3556941843) (lf 3556941843)) (node (lf 11511025036863824265240) (lf 1080963973643927606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967070935) (lf 7010456380421731205134) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 972874282441343024) (lf 3195157) (lf 3195157))) (node (node (lf 1279055281669701644) (lf 1144034161046044762) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 918844288368394372) (lf 9372081008709192351820) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175145191) (lf 7674584206371291693076) (lf 16175145191) (lf 16175145191)) (lf 3424597)) (node (node (lf 8486322021408760414342) (lf 918828887621337132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 1022424877485293588) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 8560081966206000955414) (lf 8523735087) (lf 8523735087)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 963864887183458348) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9298140892434703007788) (lf 1400875) (lf 1400875)) (node (lf 16040845455) (lf 1022424878290599968) (lf 16040845455) (lf 16040845455)) (node (lf 1085498367919587536) (lf 999920073622405142) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 81000834017446539126980612) (lf 100064484294710) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 9297996781644673400884) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 7231871351402665394188) (lf 1777753) (lf 1777753)) (node (lf 16510681304) (lf 8191210140623480274976) (lf 16510681304) (lf 16510681304))) (node (node (lf 819738705199775878) (lf 1144026463994478599) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094124077) (lf 9371864826031473524794) (lf 4094124077) (lf 4094124077)) (node (lf 1876195) (lf 990888684574605326) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 936853181466918972) (lf 3440941) (lf 3440941))) (node (node (lf 6375858191) (lf 1144040758115811430) (lf 6375858191) (lf 6375858191)) (node (lf 5973286983) (lf 9298140915524447191126) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 999880487445430292) (lf 614443) (lf 614443)) (lf 3375461))) (node (node (node (lf 1613957) (lf 1144008871808172037) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 1135006070465789998) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712273) (lf 1044959922079203408) (lf 1712273) (lf 1712273)) (node (lf 2007251) (lf 7010510430214329516058) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1135007170716205110) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 8412679166894570913844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696389844702937114) (lf 8560226075896518934540) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105000128748) (lf 120957285367844) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14563877013) (lf 139646903238740) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 9298185936127558189114) (lf 8523341879) (lf 8523341879)) (node (lf 134705812644005) (lf 999920073085534222) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227961) (lf 990910678565584966) (lf 3227961) (lf 3227961))) (node (node (lf 29140078338083) (lf 1144008871808188460) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638077641) (lf 9298239996915272777818) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 5903651740395191353366) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441003))) (node (node (node (lf 1187975) (lf 126450682675205) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 963882476215304238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 7969660049559096819724) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 972862187813437466) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 1035930177937129530) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9372026952319524274228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 675618013457858574) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 936839987327369254) (lf 3449251) (lf 3449251))) (node (node (lf 2214813709) (lf 1135024762902249558) (lf 2214813709) (lf 2214813709)) (node (lf 13624729795) (lf 8486466156383682871372) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 990876590349172756) (lf 128108608413863) (lf 128108608413863)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 8412535047308448284716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 792710506875322380) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 738672806287671318) (lf 16980484325) (lf 16980484325)) (lf 3449251))) (node (node (node (lf 5033271307) (lf 981883683739484212) (lf 5033271307) (lf 5033271307)) (node (lf 11215841098488869093392) (lf 1135039055815114798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 7969687071156861091852) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089207) (lf 738678303845810208) (lf 2089207) (lf 2089207))) (node (node (lf 5704687637) (lf 981896877879017548) (lf 5704687637) (lf 5704687637)) (node (lf 34638576115739) (lf 9298122883533751631926) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967087313) (lf 720654009463209998) (lf 14967087313) (lf 14967087313)) (node (lf 3162391) (lf 7969876242132420296752) (lf 3162391) (lf 3162391))) (node (node (lf 6375612443) (lf 1080989262411497477) (lf 6375612443) (lf 6375612443)) (node (lf 1026932878649892996) (lf 1135024762163740756) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175145189) (lf 7010510426915794632724) (lf 16175145189) (lf 16175145189)) (lf 3408215)) (node (node (lf 2751782949) (lf 8486421102795223040044) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1022424877619511318) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 999881586957025302) (lf 17114718439) (lf 17114718439)) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 981879285827190828) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 9298185928430976794668) (lf 3959808043) (lf 3959808043)) (node (lf 1071978771065159822) (lf 1130525562998865952) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1085498367650955440) (lf 6493974574551758274586) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7527046280383705464964) (lf 981884783251111990) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 8043699249423435006004) (lf 12282388643) (lf 12282388643)) (node (lf 12691760790363645214744) (lf 7231916387398939181068) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 8560226086891635212320) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 119852807913477) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1144016568389894202) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 855761998687207438) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 120959432949820) (lf 3440943) (lf 3440943))) (node (node (lf 10551960982613441822734) (lf 1135039056553410672) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7047028805) (lf 8855473100950141190230) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 8191210134026410508308) (lf 2056429) (lf 2056429)) (lf 3506533))) (node (node (node (lf 581639) (lf 100064484048942) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1080963973643681838) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948553) (lf 5682236762817187397644) (lf 16174948553) (lf 16174948553)) (node (lf 2023635) (lf 7010555466210603302938) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 102260219002885) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751396) (lf 8412697181293080428596) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510733439131) (lf 5682263785514463297550) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800687) (lf 120957285400612) (lf 8523800687) (lf 8523800687))) (node (node (lf 483355) (lf 1026938369496236037) (lf 483355) (lf 483355)) (node (lf 17114325175) (lf 9371981919621785370682) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041039229092) (lf 7010438369321756573716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 1044956073788506192) (lf 3391803) (lf 3391803))) (node (node (lf 88253503491431971867082756) (lf 810742496564248620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 9371981942711529554020) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 7231817313704694988822) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 1187973) (lf 138546786975749) (lf 1187973) (lf 1187973)) (node (lf 26941189349415) (lf 138546787287086) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 5903633720499123699724) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 8191210137324945391642) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 1135009369000722437) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 8855274924974350483510) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523604055) (lf 7674521152677973508110) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 990906278371524646) (lf 3211529) (lf 3211529))) (node (node (lf 4093861901) (lf 1026940570734198874) (lf 4093861901) (lf 4093861901)) (node (lf 55531042021443) (lf 8412697194487219961932) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 720657308266528788) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440973)) (node (node (lf 56628003282983) (lf 7527109346167288709164) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386380) (lf 1022407284896333838) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484269) (lf 7674593214670058078230) (lf 16980484269) (lf 16980484269)) (lf 3391869))) (node (node (node (lf 11476770955) (lf 1035926879268028468) (lf 11476770955) (lf 11476770955)) (node (lf 11879686289) (lf 819754093865517108) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 720652910220017676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 7674638256163890004000) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 1026932871938015239) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 9371927874227233570870) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14966988961) (lf 7674566188674247294990) (lf 14966988961) (lf 14966988961)) (node (lf 3440925) (lf 8560289146082511536176) (lf 3440925) (lf 3440925))) (node (node (lf 4228128783) (lf 1135032459349426276) (lf 4228128783) (lf 4228128783)) (node (lf 12027664485213765386246) (lf 1135026961187029076) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175145129) (lf 7231916391796985692180) (lf 16175145129) (lf 16175145129)) (lf 3277145)) (node (node (lf 3288670245) (lf 1026915279752036396) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1022439171270885398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 999881586957058070) (lf 62129856913489) (lf 62129856913489)) (lf 131950321729543))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837764097616855084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 8412679162496524402732) (lf 7046897705) (lf 7046897705)) (node (lf 14966988999) (lf 1130507970409906202) (lf 14966988999) (lf 14966988999)) (node (lf 7583965233) (lf 990900779739562006) (lf 7583965233) (lf 7583965233))) (node (node (lf 11476885643) (lf 1144013269854748677) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9371765743541136310324) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 6125057699778824273932) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 882793492458733600) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 1080976069681348684) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078618) (lf 9372026953419035902006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122060556402896) (lf 738668408241160206) (lf 122060556402896) (lf 122060556402896)) (node (lf 3522847) (lf 122052099407928) (lf 3522847) (lf 3522847))) (node (node (lf 6375563287) (lf 1080990361923141637) (lf 6375563287) (lf 6375563287)) (node (lf 14430036163) (lf 1135033558256894036) (lf 14430036163) (lf 14430036163)) (node (lf 892971) (lf 936830091722686484) (lf 892971) (lf 892971)) (lf 3440987))) (node (node (node (lf 106501) (lf 1035922479140667397) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 9372026947921477763116) (lf 12550774955) (lf 12550774955)) (node (lf 1513254010118275088) (lf 138000520937520) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974931) (lf 7305631313796454940698) (lf 974931) (lf 974931))) (node (node (lf 79174434898054) (lf 1035927978779656246) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538661834773) (lf 963869282075836468) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384921) (lf 936825693676208140) (lf 14564384921) (lf 14564384921)) (node (lf 2056411) (lf 747687702123823140) (lf 2056411) (lf 2056411))) (node (node (lf 5972893717) (lf 126450682986501) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 8412697184591615311930) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 8191210130727875624974) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 1044949469739221052) (lf 3424565) (lf 3424565))) (node (node (lf 1319057) (lf 1144052852273938437) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 8486529214475047567450) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 8560172037099036901396) (lf 1958091) (lf 1958091)) (lf 3457383))) (node (node (node (lf 139269) (lf 8926167086) (lf 139269) (lf 139269)) (node (lf 97318390292621) (lf 963872580610506798) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 5682263784414951669772) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 8560081968405024210970) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 981886982408585274) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8855464075059188760628) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 7231790287708884205582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555360443547838) (lf 792724797640802342) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 120409073868939) (lf 1035945571099918422) (lf 120409073868939) (lf 120409073868939)) (node (lf 1556640) (lf 981896874993287244) (lf 1556640) (lf 1556640)) (node (lf 57731273252903) (lf 6125012668180596998164) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 125906229436579) (lf 9297969755648862617644) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 9372026979807314968678) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 7010483406417541988374) (lf 8389501005) (lf 8389501005)) (lf 3359091))) (node (node (node (lf 1384593) (lf 819754097153851444) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 1080983764853276718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308434414017740820) (lf 7969669056758351577100) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 8191291202118238208026) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 112155823800325) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 8855355989767643299894) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827031) (lf 6125012664882062114830) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 882802288551755824) (lf 3195149) (lf 3195149))) (node (node (lf 1279055281669750804) (lf 1135026961187028997) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 97926090784102505085681668) (lf 9371981929517390020684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960348811304) (lf 6125057704176870785044) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260753)) (node (node (lf 127005875298467) (lf 8855274919476792344620) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1022405086275698708) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 7674638250666331865110) (lf 7584210991) (lf 7584210991)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 918828891043889196) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 8412697176895033917484) (lf 11879653541) (lf 11879653541)) (node (lf 13624729743) (lf 1130525562596212762) (lf 13624729743) (lf 13624729743)) (node (lf 132507057856689) (lf 8560226081394077073430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3020038157) (lf 918834388467810358) (lf 3020038157) (lf 3020038157)) (node (lf 3557187603) (lf 8412553066105004310580) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 8191093036038052151308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16510779624) (lf 1044923081459990560) (lf 16510779624) (lf 16510779624))) (node (node (lf 118207768879251) (lf 1135019265344110668) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504365) (lf 8043699252721969889338) (lf 33539064504365) (lf 33539064504365)) (node (lf 120960776274080) (lf 8191102044336818536462) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260711) (lf 999913472794427448) (lf 3260711) (lf 3260711))) (node (node (lf 4228046863) (lf 1135033558861054054) (lf 4228046863) (lf 4228046863)) (node (lf 1646665) (lf 1144052852273938516) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 936830091722719252) (lf 909355) (lf 909355)) (lf 3244383))) (node (node (node (lf 1155205) (lf 1080958476085460999) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 98961684070446) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 1130525565012131902) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 8191075029336124031002) (lf 2023669) (lf 2023669))) (node (node (lf 3288473615) (lf 1080963975187660854) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 1135006070466052148) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909840411) (lf 8191210129628363997196) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020088513050675347516) (lf 8191147092427720228900) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780631) (lf 138546787287045) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 9371927876426256826426) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 8560226076996030562318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 127558113624124) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 819749693805674540) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 8855473103149164445786) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 8191327227616722354196) (lf 2056395) (lf 2056395)) (lf 3342697))) (node (node (node (lf 598033) (lf 119855827861550) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 1135009369000722478) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 666609714691473420) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 999883785980280858) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 1035930175722176517) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680279) (lf 9298194940028278063156) (lf 34638307680279) (lf 34638307680279)) (node (lf 16980353243) (lf 5903633721598635327502) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 120957419585574) (lf 3162371) (lf 3162371))) (node (node (lf 119859250946186) (lf 1080981567373705302) (lf 119859250946186) (lf 119859250946186)) (node (lf 1597507) (lf 1135019264605585484) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 7231817312605183361044) (lf 131407277777063) (lf 131407277777063)) (lf 3260741)) (node (node (lf 125906229502117) (lf 819749695819005996) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504331) (lf 1022398488668962828) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 990879889018322966) (lf 16980517101) (lf 16980517101)) (lf 3506547))) (node (node (node (lf 1646761) (lf 98961684070405) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 1144039658134208558) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 6125012663782550487052) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 999920073890840602) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556974613) (lf 963882479369502796) (lf 3556974613) (lf 3556974613)) (node (lf 1405154423445192728) (lf 1135007169977679926) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17114587355) (lf 7231817309306648477710) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 120958090706992) (lf 3277077) (lf 3277077))) (node (node (lf 2214813719) (lf 1144034161180262490) (lf 2214813719) (lf 2214813719)) (node (lf 8412634141899923931268) (lf 981902372551442516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 990882087907393556) (lf 132506789404841) (lf 132506789404841)) (lf 3473749)) (node (node (lf 1035927981128999046) (lf 7896125292435443646508) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306155323533) (lf 1130511268542185492) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 82467399073814) (lf 16175194343) (lf 16175194343)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 963864887317676076) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 9371927868729675431980) (lf 3154485291) (lf 3154485291)) (node (lf 1071978771065159878) (lf 124809335013408) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1085498367919587504) (lf 1044956069896192022) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112711552835723) (lf 100064618512438) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170915) (lf 9371783757939645825076) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 990883186882166796) (lf 48934106603593) (lf 48934106603593)) (node (lf 16376463576) (lf 8560145022098342395936) (lf 16376463576) (lf 16376463576))) (node (node (lf 963853893275631750) (lf 1144026464598868044) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860077) (lf 981886979388637242) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 8191147080333092323342) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 120959030247484) (lf 3457325) (lf 3457325))) (node (node (lf 10551960982613844508694) (lf 1135039055815114757) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047028807) (lf 9371927891819419615318) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 1044916484390223892) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391845))) (node (node (node (lf 122887) (lf 1144008872278605868) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1144013269854748718) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432137) (lf 1130531063778312272) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 8191102050933888303130) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1144014369366392837) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 8855401024664405458996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696388194831515674) (lf 8191327223218675843084) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139105000128732) (lf 855774093315112996) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14563942553) (lf 139646433132551) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 9371972912422530613306) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 5682272796012252938260) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277113) (lf 999920076843630662) (lf 3277113) (lf 3277113))) (node (node (lf 55528894275619) (lf 6715425585324827770924) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 6493947550754970746902) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 1253511) (lf 126452763508782) (lf 1253511) (lf 1253511)) (node (lf 1062946280693907596) (lf 1080976068271767598) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981902380672499858) (lf 990873291277369356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852564533) (lf 120956614311962) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422740499) (lf 1080966172666970117) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 9372080995515052818484) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 7010438366023221690382) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 120957419618342) (lf 3514795) (lf 3514795))) (node (node (lf 4093911067) (lf 1144031961552699397) (lf 4093911067) (lf 4093911067)) (node (lf 8338874188302428700867) (lf 8855401037858544992332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 8191048004439824875540) (lf 131407143297191) (lf 131407143297191)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 8855256905078282829868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 124803965485068) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8191093041535610290198) (lf 15906676941) (lf 15906676941)) (lf 3187075))) (node (node (node (lf 1812062219) (lf 1026919677798285317) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 1144046255204073518) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641372183) (lf 990876589812301836) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 747685502832132128) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840614172431630340) (lf 981896878013235276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 9371909859828724056118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087265) (lf 720654009731645454) (lf 14967087265) (lf 14967087265)) (node (lf 3211543) (lf 990906279042613296) (lf 3211543) (lf 3211543))) (node (node (lf 2214780943) (lf 1080989263820882020) (lf 2214780943) (lf 2214780943)) (node (lf 1630279) (lf 1144031961552699476) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 7231871355800711905300) (lf 15638241481) (lf 15638241481)) (lf 3424599)) (node (node (lf 3288670247) (lf 8855355984270085161004) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 124809334931478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958119) (lf 855766396733718550) (lf 1958119) (lf 1958119)) (lf 100064484048903)))) (node (node (node (node (lf 1597587) (lf 1026915279751708677) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 9371972904725949218860) (lf 3154468875) (lf 3154468875)) (node (lf 1071978771065127054) (lf 747687706351681572) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1085497268139327664) (lf 720660606532976666) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 918828891447050372) (lf 981884783385329718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205854838808) (lf 7674638245168773726220) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007707) (lf 990910676015448096) (lf 1007707) (lf 1007707))) (node (node (lf 3825410071) (lf 119855693643860) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 8486466146488078221370) (lf 8389107765) (lf 8389107765)) (node (lf 59930430971973) (lf 936826793187835918) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457327) (lf 999906875724562492) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 1144046255204073477) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 9371981935014948159574) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 8560145015501272629268) (lf 1941707) (lf 1941707)) (lf 3539301))) (node (node (node (lf 1171591) (lf 102263507337262) (lf 1171591) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 1135007169977434158) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16174948497) (lf 6124958620587021942796) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 7674638252865355120666) (lf 2023603) (lf 2023603))) (node (node (lf 9731956877) (lf 102263507550266) (lf 9731956877) (lf 9731956877)) (node (lf 134152566751380) (lf 8486484157588052852788) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733373595) (lf 5903624714399380570126) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523604031) (lf 999889283538452516) (lf 8523604031) (lf 8523604031))) (node (node (lf 745499) (lf 1026938371710943318) (lf 745499) (lf 745499)) (node (lf 140200551866551) (lf 9298239979323086733370) (lf 140200551866551) (lf 140200551866551)) (node (lf 8707908163813707907236) (lf 7231799298206673846292) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 8560289163674697580624) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 7896017206044386557996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679563) (lf 9298240002412830916708) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 990876590483390486) (lf 7584194605) (lf 7584194605)) (lf 3375473))) (node (node (node (lf 1253509) (lf 138547391594542) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 139646433132590) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623812) (lf 6124994649384040972300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007221) (lf 990899680496353306) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 1135009369605242938) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9297996782744185028662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1576329145188302934) (lf 7969669057857863204878) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3227913) (lf 999920074696146982) (lf 3227913) (lf 3227913))) (node (node (lf 2214764557) (lf 1026940570868416602) (lf 2214764557) (lf 2214764557)) (node (lf 46734412161093) (lf 8855419052257054507084) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 7231844334202947633172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)) (node (node (lf 56628540203047) (lf 837764094328520748) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124496039062568972) (lf 1022424877082640398) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906480301) (lf 990883187553255446) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 13624254603) (lf 1080962874132037637) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 8043600170231632674868) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 7231844329804901122060) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 990888685782564896) (lf 17114783959) (lf 17114783959))) (node (node (lf 98966046916740) (lf 1035940071326973957) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 8855464076158700388406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832836817) (lf 7969714093854136991758) (lf 14832836817) (lf 14832836817)) (node (lf 3490077) (lf 104457765879864) (lf 3490077) (lf 3490077))) (node (node (lf 6375612431) (lf 1135032459483644004) (lf 6375612431) (lf 6375612431)) (node (lf 12027736542807803314182) (lf 1144034160575987796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8855486620552901755048) (lf 7674638249566820237332) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293529)) (node (node (lf 3825541157) (lf 1080958476085788716) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1130525562327777302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 990896381692985366) (lf 62129856716849) (lf 62129856716849)) (lf 94566925844524))))))
set_option maxRecDepth 524288 in
private def p28219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30843cc87d50fc21abc11c82af058620023d9c26f0a2225a44d488df131e243433485e904fe170c1de883110be086419685970f6a1ecc3ea87df0f4a1c6c837826906ee3fd2837c5e90a911b7e3e986df00a14136215904d00a141b63cc87d50fc11bd63eb86f4a0d712ac03850698fbe1f2431646ed8fb21bb24afc95f00e130ae2d28c2b20a1419e39a8720a0cb12ac21fc43f00e1418e1458291150941863ea872ea0bf195c82ec7d50f9618b2615c6390c6230ac348505b8cd217a420e841b09aa0ddc3608ffb0a91414e81b87408ef319bc23c87790a9130ae82c8613185612ac82385af0b4a414a373c7d90dcd415e09b80cd00e1414e01f8045083530b618b83131001233631c8631119a15d43474c2b8c721694318857b0c2a0ecc3464941819e01c2466c8cd20ae18c431c868f0afa15ec348905b0d4e1a941419053130a128c61584f3185a135c4a0893f00e1416e2d290518866186a4bfc19f0699233682b86310c721a3c2be857b119a0c444bf48cd8b4a1aa446688cb20a24174038497f8c861694318905b057e00c418c897f00e2411c82ec61b019e0d3282dc3191591416631c86310d1d415e31c863109561a4282ac6130699257e09b834c92bb257c4ae8070a0a7257c4ae9046a0a323344659046a09f1cf439646e180a21b843be504d8dbe1f4c3b2498593062614038504b818a01c20a7c6a70d5205360a6814ea093128c247414d802e0532823c283050201c2822c219062e0bea821c11f025611ea0fec1fd0379410634f829102863da4259903f8e8a1d243c650318ce640c281ec7d50eed408e81186c4a07703440384f998d4205047cc50398e921d1281bc7c30f4d3f9e2cb8fe70e813f8e35083291fc540d63508291064e0bda819c29d0fb540c608482d4a05f173c35a502d81260d941ef502b8d520a6c19c830ca05310bc20d4f47877e0fda7a2c6a91e8a0c2c7a3829f054240127bec6a90d6e1ae431b8f7ca04f1b840284f458d5216cc114822b1e891cd63e987348eff1dfc39cc7910e714096225847a8db31b6438850238c7e0c12810c7b70b2d407e2f886c2a003133c35b863509851f763548649053e0a8480084ca8da71b4c3ee43cb87961dda3c1c7eb0f0540762f68f909f071aa40a383cf1f06406e354822b028e0c2a80cc5f31f611246070811a891b124431e848ca02f17cc2da43cb8faa1fba1e3c3cb078e008a80ac5130a99404e28b85f707161a0c2b05011877e3fda807c67f0d85403610682090a79402e28b851b03d51ee63dc8596a0131b643d885969eab1abc2cb87db0fd61ec27a4cf551f211e2e3c58f491f211ee63dc84b10daf1b5c3c550078fbe1e12802c3cf2001400e044814520030f340114f859f0a1e127ffc01f02953ff62b2854a9ff73fc43f74ff98a32146c011475f8f861d7a7b8c4d11ee13fde2ef8fb09feb028c20d4ff38a2a17647d84fe585363f9238ec71d1fe31f543d24fef842e09cc1334fed8b5216641294feb8b5216941824f539ea6165a3bcc7a70f861de27e8c6c11fa2099a7f4c5970f123f9e3e187b69fcb16a42d2833906093f8e14882f69fc3087414882fe9fbf04c408a4fdd888611e27edc26f06893f663c187eb0fb53f5e34e86c11fa209aa7eac7c30e3d3f4e34e821d065a09b43608fd18e3e1f0c3f84fcf808607a27e6c9c513921b344e34fcb85de014439b86e18f7a1b822a7c0430a9e07aa162c033041206b40ea42bb857618dc16240df8086082c0f440dd81be03743254fc9852a0c127e3c1150d0e045a7e2c29305c93f0e018865f02013f0631f864909153efe27e861a9f5315541d58fa89f7b06b40e981d11f77199415f4fb9835a074a7dbc65f057d3ed6021822503d53ece105820904a53ec635482270b693ebe2fb83bf0b693ea60218fa881f3036c07c4fad84060baa7d5c3c30b693ea60f6802107193e9e02283ab00e13a7630186071d393e9604c809b0bbe094a04cc02f01311c263ec87089cf3082402181ad03d939de73c8e770086082c0f747538fae1d4a7d1c43700e13e8634d8f9b096a0be43c186251f3f1b647cec7db0d5d3e6e34d873b0e861b6436b87db0f1612cc25a86230b0a1aba7ccc2fd0c5612da7cbc22704b2094c185807b0192026a7cac1bb06361b527c9c6a30baa198435a4f918d3a19b419a86c09f1f0ed40384f8d8ca21a7433584431f173e2c35787db0db21cec3e382f70b2618b27c5c5830b0e18b417b8f898f961f5439f4f8781b203fa7b1c6a709c63d8a36ac3650caa024c288852d0f321b5438a875d1eba16541ef429d8fd61cea0f1c29d03c60b8a7c2c6d30fd93e0e32484ca9e873d0c2654f81870e008a7bfc6a9044e0c227aec5cb1eb93d6628886570b8a3d627bec5a106093dee14a82c29ef31e0c22283650db21da422f4f778a2a14ea7bac6870c953dce3538f569ee3176c35c4f6f8d3a0cbc09e831504320bea7b6c31b037603d46b54f6b875e1a327b4c14305fd3d9e08481969ecb1a9c22684ed1ec70f242614f618d4e113427683c909953d7e3f6873d8fbe1cf27aec09304853d6e14582f69eb306ec2964f57879211342654f558b2e1fb47a9c7df0f653d4634f844509613d3e1a983a50cba0dc27a6c69f02860bea7a5c7eb0fd13d2636b87f29e8f1324324830a9e8b13247a1c45308aa008a365c6810d95) (q (ReplayFast.packedGroup 6 0x1a6c2f682170d5e1f8c3ed87c30fd61e6c38b87b70e76149c296823d0486165c7ad856307aa22ec21c826f0c3d1b6636c873a932b0c8c397869b006a14ec4ca883b10f221a42e0864f043a04f460f82fa932b0c8c4a9c72f12021a6c01a853b0ffe201c4108f5b128b1cec3f58f9c920300bc0199078917318d423f869091333e7c4c1472f8e5e212e32f829512a51cbe0298061001a24040f4907b006600bc84780350a761cbc846884b113222e418e883b111221f419981df1d5208e464948b9806200cc3ff8837100220a419981df1d520abc6ba489980a6018400681e9005e00cc01a8899117219b44a2883b10f221f42f68217066614440ef8ed91d52324c29182350a961c7638e8266928b014c030800d03d2251442889730666077c768494583760cd4494c0331d6d22e601988651112260c4ca81bb03be0cc475448998d3600cc3ff88371002208441485ed066619b432985c103be3aa42a6c54d0d5d212e019802f211e014c030800d03d2017400488a310ce22e441e88030b8206ec10b831d109608f405383371d520984684484b863a193c2e087b18d361c643a487e70d5d1cbe0298061001a017c48081e920f600cc017908f0d3600d429d805d00160024191833b014e045484a87b10cda1cbc425831d107621f42f6821703be22646e98d05190e064411b8fd09133085c2f6823304723f4462f8191187d212e18f88008e5f00d429d8061001a014c4808033005e423c0f4907b06764254191869b1096214443c882112e6085c14481df10ae17b433687e30fc21f6c3e187d50fd61c7c39787e904da226416a48578b92194c44e484b806a14ec030800d00a6017c4808033005e423c0f4907b06764254336800b022a0c8c2e0864f1b42212c41d887d0bda077c75388570f861f8c44e4857842e144401780350e3e1e9c133854b046a148c64a484b8cda0c8c019828903763a9c42588570bda24a433c8dd5128924a632785c10a221a6c494909b0fd61f1c3f4862d0d82110426a84dd209124a632785110d3618d44948f9d0fd61f1c3f4862d0d82110c26a9049a0922512425c2890cda0c8c01985e903be425c33c884b1bab04246ea50978c9e1704288869b2132426c3f587c70fd218b4360844109aa137484b509b8a221e5429385630d1d426632785110d3618d44238f9d0fd61f1c3f4862d0d82110c26a9097a092212a7cec64f0b823d5e34d8f9c9b4319b4191907b00661ffc40088290bda077c7538bf30a9b0a2428887e30fc21f0c3ea87a70e5e15342a582d306ee158c29182ad1b412fce3278bdd8b82227634d86ae8f6300cc017908f06764254005805f00a60454004805d014e1a6c4518867107a200c45385c10c9e17b418e8217037619a42f983230066422c3d887eb17e62f743f4889983221b023d8c5110646422c3f587b10fd2165c36083bb09aa137426d85b5113222741818f56a12b014c030800d03d200cc4328889130622e441b8995063a424e0dd909183be3a9a83dc51720f5423e13f822704a9240633d829b1fea07ac2b685ef1201423633a8da6a11714443ca87110a4e08f4844c56304de185a758ceb11baa0b3475350878f861c5a842c6370d1d42062f98433083d3d6e10e8f5aa0f715b433b8bd8a0a317cc8284e978ada17bc30b4d9f8896135c2594cb19b3e32c40af8e9698fb31cc63e81591c4131ce0a9815f18e53e7e2e086530d3623944328eab843a0a2c738c2f7183f3e7c39d4953806200cc16047298212254a22dce71123e15b44c78563006a14ec4be85110062014c006803300c2217c0f585eb20f61ca4459867103be307c7558d670a961e8c3ef87c9057615b44c788b30ce200d429d897d0a22220c32b82890c5a116c49847298e52220c82cc65f20b11ca633d885f00c2014c48f856d001a07ac83d8563006a14ec4be85110cae42141718637050e0a6c34888df0d42087484088310b8a0c3c29387950f321e6c3f587d50f861cec38a872905fa090c0ac82b4a10300bc0199080a10b217c02e802f0012014c01983430672237c12d80a710620c3c7538ead04c2341a841c6a1043a0c9417b508184fe09542d485050c3541fe3cd87c30e5139c648f856d131e00c40178053001a00cc030885f03d641ec83f891f0ada263c018802f006639c401a853b12fa247c2b1834d0cae1444137827f1062171410b85270f321f5438a823d061e0d1c19c88dea0ff220c32f90591ce322cc0ef8d67190e057c738507d8f321f5438a507b806200cc83d82bb110541ee01a853b12fa00bc01981bb106241e613f825aa0ef152c82982f6a0eb16a430d50739faa1d027c4cf890c5941c6273850ca0b300c4019829305813fd619c82e29eab10bc30a4da78be21b126d0c031006a35dc6d085471b4d30ae01780330c2e16a412a4c2186720b925ecc5ef0ab9247e2f9890188661852466c67909461a323d9c67b0d1d14ee28a865d0aea14ea321c4330c851a663e1879a8c8730ac017803520b215b42b188cd0a221a9c35286990b5e1694354861b07f61ecc2e0864f04fe190c45f881311d224d4494891f062e08642f483bd1ea9190e327803100661a9c35286990c861aa43188bd91226240445d880b11ea21043348317088a0cb47c5828b058221b25ecc64f0b8200c40178033006a144434c86430c620d942928bd917de) (ReplayFast.packedGroup 6 0x165c1ac810504d2028c20c84e309ee2be41fb897e820b28f445688a904c20414238819b017204a47388fcb1be104162d385a5115a22a410d8105204a11ec0ce8af9088204ec27184ca84370ddc2d38ed90436105468c8d2b1f9613ec05c8cfc84373c3c20c8fcb014e02d403c8cb2820f22b4454869504da12541308aed088611ec0828ed91a5e105479f40a5960228f434d8c350fde1f543bb87f10f861c7c26e83370cde158c34a84951d2e0e5c2a3837b15da110c23d8105020e02940f98205040e07bc76340a586ee2c042f588ad1152086c13580a3014a05dc20c8fcb09f639da10dc8ad11523b6410d8f5681af2c1406b8b0115e619bc51e85eb0a261a6c12e854b0f421e8c3d287eb0fbe1f543ca87db0f921fbc61a8b070e66193432e865f15fe2bb454185c10886149c31682a50d5d30d619b84dd183d09766e4825c8e6719d434884950d4a1b1419186c309aa17ac289869b09de2be4225877906760ddc56e821d02861ccc25980a30f12106c3e183bb077e1edc2cb85c715cd1cce35286750d861b1426a869b0e65097651e8b010bd6144c34d8af3115601c412e8ea9160e0cdc26e8c1f0fe21f0c38f87b704da15e41088aff0b821f2c134859701460eec82d47cb842a085c12989d684db1a5477e84f31df509764558071160228f40ee8af30cde17ac289869b04ba097c130826d0af22bfc2e0864f0f962c1c26e8c1f0fd21fc43f587c30f2a1e9c3db85250a92165c1ac83770776416c20b80a709c601e457c83fb12ff0ef457347cb8d4a19d436186c509aa1a6c579873389de2be4225833b15ba050c25987850fbe1c0c4bf819884db2c04579866f0d3628f445688a90d2a3e7c7548b0709ba307c74b87ef0faa1ddc576844320863b6461a8c371ba634ba06bcb051d6e28f406b8b0115e619bc2f5869b1d522c1c19b84dd183e3f447eb87ed0b2a028c3ef835509c61e14576821f9ea22be206bc563147a2c041028f9f040a158c34a849515e619bc2f585130d3622b44548ea9160e0cdc26e8c1f1d2e1fc43f7839706f61f0c3ea871f0eee1f2c5768651088618b423d904301ae086e7e582ef015e1ccc13687d70436087c367c6cf000d3e7e34a849516022bcc337869b147a22b44548ea9160e0cdc26e8c1f1d2e1fbc3ea877715da3d5c2218ed9020a11ea7abcf0f09e63c3276cc0bd1ce13ade2b18a3d15e62c0458285470d2a3aa45838e97866e3a5a755c0bd1f953aa6352867509d61b0a74bc4950cde1a6c26e8c1f0fde1f543bb8fdd15d939c61c9904c9bab04245304dd3814e020c04285b49b93069c1a64355883e10741aa838c9b43317469c81591b69113e2278451004535d67648ee1059a378a684c5e90a953416319863b0d1933ee32e85750d19324e2e281bb0479321e34f869d177130ae022848c983f17ac33486c08d2f19e424786350d211a5634a862f0d2d2656345813892a724a42874945826a1a5a494c4a920d524060988690913312ac286488d8be60efc20e487d8cf60b8a42bcdb102be32e23fbccfb1b92060c71247b19c5a373c0c18d008f370044009814a8e7717cc217861a83d300c401982bb03d11cbe40187ff064a201a22dc5130bd619c444642719052200c3ff88070a2617ac33881df043a41da0f4c64308b61cbc3fb81e9211a09c44348889120220043cd87db0fd61cec7b7479b806a14ec5f9887884e3190c0f4908d08b61cbc3fb869b006a14ec138879b10a2232c4c1832d10ad1e6e321845b0e5e1fdc0f48271037642343cd883f10ca0cbc494479b8376116c2e487f7042e1e6c7ed823c8f37194c3d84271806a14ec1388901104109c6329908d0e5e1a6c01780330b8209c4144879b0ffe20fc432827f04aa0ca444c479b8e5e254c192833311c909c6017803300c209c43ff883d04fe095433d8e970b523ed41a5861b05c618dc2a6c5050d2109c639789530656423419b88e483d3116c321872f0fee1a6c01a853b00a60034030832304e20b1c0f4907b0a9a20ec43c886910fa144410e8291128a0bda2a6c05300c20034321845b0e5e1fdc13882c703d241ec191869b006a14ec2a6879b10a2232c4b982171eb6144c4a2c1df0ce217ac3a087c30e3e1e9c2f982672112152a3cdc45b0c861cbc3fb82710a9a0a24191869b128a1e6c41f49458c86116c39787f704e215340dd800d0b92194c0298061058e07a4191869b042e25147ad873b0fd617cc8454945837641ec22d87f700664244468454d80a6018400682c703d241ec191872f0d3600d429d854d10a2232c41089731eb609fc28981df0ce217ac3a08c2b0f86158c3d3854a8a9b0a2432983230e5e1a6c01780330b8215343ff883f04fe095444cc2151ce122360ef854a8a9b014c030800d058e07a483d872f0b82194c191869b1d56170432983230d3600cc46881df0ce217ac2a68ea68fef00bc0199079185a21a418e880684e31cbc01a853b132a1724138887910ce21a4327833d11123dbc38bc73b0fd63d5a138c5c906461a6c01a853b004a194c38b888d11461fdc41e821d05163d6c28881bb0e761fac3ca87110e4a149c296823d05620ad4102839d04e204947e5471786461a6c01a853b0e2e214446588579eb61cec3f587db10ad1c5e191869b0e2e20fc145879b8432251417b47178376144401a853b06460cf444c86530b92))) (q (q (ReplayFast.packedGroup 6 0x176c12e4f9784fa09ec0384f9588be3e2e3b687868f731134265864b0926039c3e440a5814a1ee47c3c67f09e23ada3dcc0a5160e1ee426a84db15f20f2422684cb0cf2128c7b8c48f1ed3038408a47b98f7202927adc6dd0e4609e27abc48d0916114408a4f4f89c2113426147b9947a2c1c19b8b010fb21fb436987f10d3219e45768f0f0f722c127a1c2131e7f19742bf4f0f8cb6097434785b70baa176c2b18aff15ce39de32a8bdd86ca14923dccaed0cf2194425186910cbe19745418aff063e2f72052c0a5160a1ee40528b05160228f4583865b1cee3aa62cc825c9be3087417f40a595e6029426a8d9f89ba2c1c1aac6751d6d0296052821f8bf23aa2052c0a5147a2c1c78785630d2a0cdc58087d90fda401c3f88fd504de2bcc33785eb115e367c1bb85471be234ac1aa8aed0b2a138c10f4f0f947a2c1c052833716021f643f8903715e617ac337854906ee1fb48038fd5115e37c41aa84e315f23bf609f87c286ab0d5476cc5a7083137c613788af1156028c061826900e2085c13d89d6814b22bc05287b91be13b1e1a9838c8f73196c33a86910f72135475bc5f90abd1ee65798b01147a17ac2898eb70b3216dc2ed85dd0abe2b9c4eb821709de2be434f844b077a1ee275bc21b0bf213cc2af4df19be228f45838b01115e029473bc65b066e2bcc26e87d90fe21a742f5851304ba167c2db85db0bba2b9c4eb82170f320ef457c8e770ac61a3c31e84e31d2f133c2614e77866e13743ec87f1206e19bc2f5854906ee138c20b4e718d9e1b426f8c8af014a16646e9c65b04b9372626884cf15ce2bb457c8da7877a3d426cfc6cd1d2d1cbe32b909a84e31cbc1384d2f8d3a416a695c69d1fa134663548f969a131a6c7c541058432041267ec03f1ba51de62898778990f10f48324c73877a3e6261bc327208130d63538f42983f00cc7de4bd9805e3e924bfc6a7200122e63529022915b17b47e946d58b961b523f5c6a11ed11f7e34e8c348fb31a7460f47d78c7a22e23eac16118e51f4e3508f5a8fa3144c83747cf8ba641e23e6c5d3211d1f1e14d8ff48f871a746cf47bd8d4241120fec02b03f91ebe2f38fee8f43089c7d94797864a3f8217dc6a105f5149628885248a93144c2a441bf805606fa0dec02b03790d9e016836686d300b41b44095804e0252085c039021503de01480f683c300ec0f0436b805a0daa1bfc03d06fd0e0601e838086fb00f41be4383807a0e0a2a5c5130a951c4e3ef87128ed71f7c3b547938fbe1e5a372c7eb0dc91dce3f587a08ecf1fac3b9474f8f7a1d3a387c7bd0e1d1c2e3de870a8eb31ef43b347578f7a1d623a4c7d30ead1cc63a487308e571d2439547198e921c62383c7490e0d1c063a487008ee31e4c3b847618f261d82382c7930e091bfe3c986fe8f331f0c81047278faa1c9a3b6c7d50ed91d463ea87988e8f1d1c3a847ad8e8e1eba3c0c7470f011e463c887ac8e471e44391470d8f221c32003c7d9000d1d363ec874c8d9f1f5c367462d8fa218b23ddc7cf0c591ed63e6862c8dcb1f1c31645978f76165a371c7b50b2d014637280508dbb1b8c02846db8dba0142368c6db00a1001e36880068e8b1d143a4888d8fea1b023f4c5e30a263ff23c2c4db065e050c17c862b0d3a0bec2ca86290b1e1b043f687df0f0a12e217bc6a105ed0bfe35082fe85f31a8417c42fd8d420bf2360c69d0d8112d634f84b489731a7c25c44b18d3e12c2259c69f096512de34f84b68a4f1444293452b8a2214aa294c5110a5114b6288852c8f97172c7ca47c980823f7a3dbc6a521191e9e3528da68f4b145c5ec4777885e223239dc5d10e75190e35186428e671a8c817471f8d4a407a365c6a5201d1b260208fc68a9f082c2a746c784123f3a362c5152019124602084908d871a8c7b846b98d523f2235bc2091f711ad61068fa881f300c407c41eb808607aa0f6c04303d907c602181f0871b01141c646b38d4a1b1a357c6a50d89158635286c88abf1a94361455d8d4a1b2a0f7c04303dd074e01981d2898f1a9c26344c58d4e1312186c6a90619132e35384ca89871a9c26144c98d4e13222adc6a30d6d027e017809e813700bc04d41b18a3606c21abc51906ad03fe01880fe81f700c407d45438a2e15822a0c0311f0d045e02081168237010408d411980820462053c03f014d0276017809c814300bc05040fd806203f208ac0410229040601881008a7b145429e453f8a2a150229dc5170abd0dee28b855c86f3145c2ad41d1806607420ecc03303b1075601981d483af00cc0eb436f806a0dba1b6c03506d90dce01a837286e300d41b84375806a0dd2182c6a906090c1e354830686131aa4184430b8d520c2a152c5150a7d09b628a854284d71a8c35c425d8d461ad210dc6a30d65077634d8c868333173429d41078086402a06bc0351e9d029658280a501ad041618b8104814b02942cc8ea8820b050c7cd8f4c814b167c2cc8b0115e628f434d8b07186a1fcc3c987050fe21f0c3d383370bd60d340cf80a509ba19bc289854906ee416c20b80a309c6066409f8af881af2c1406b85a716022bcc3378a3d0bd6144c34d88ab023217e4583833709ba30d43f487f10fde1fcc3f587c30faa1e4c3ca871f0f4e1edc3bb8705014a1524684837706f20774083834d034e01c42bc821115fe1f2c2e0864f0a4a) (ReplayFast.packedGroup 6 0x410c7c850bd8cda1e1c36b905d0fe616247c850bb8fb23fee7fd845aa1730c7444e50b78a2619c482e50b5852a0c1a859c327168142c61158308a0cf0c64833503584320c5c81a50af8dca1f6a855d03f096942a61448a92a14f16cc12b50a3889611145b9508b821219cc81250679f360be27f5c13102313f7e198832714993ea67bb8ad306222cfa7bbc31f06322a4a45cc5990b4222e273bc62f0c6e3fac3574dc99b920c7c18d8a249b932b4c19089c484f3419c13c4c1b827a0be2583ce1302ee34ca57fc12f02292bce0e78aed8bb209b2573c28b05f92b7610c82fa947b110c22f47b9844e0c1235ec2950c9511e611386b8854f01f404c40a5814a3f7c80f8b07054e11e426e909915e511e61538635014a3f7c23c8af90d7a3a5c58246bd9fbe0a9c31a80a508f22be44578ae70c5e407c583865d15fe2bb42e08365147a125425187b915e6178435e908a947b197457f8aed0c6a22bc57383650b82197c541864d147a2bcc221906e947b197457f8aed0c6a22bc57383650cbe2a0c317848f0916035c2a080f51b4922be1e18fa88f73197457f85c10a22197c5418aed0c9a18d40528fdf203e2c1c2518af30cd6110c56e4479a03e2c1c84c8a3c854f02947ef901f160e0a9c26d84dd15f22bcc35387b8854f0a9c5828f9915ce02947ef8677094211e457c84cf0436175457f837515da0d9479944798bee2bb433b8f9915ce11146d387890f0e1a6481e8e770d1a3ddc1bc849509460ddc6e48af30c4211e2153c0a50cee1a4405285f7115622bc7ef8677214e2be457690a315e612542558119215642b457385c70886194480f8b070cd619dc34e90a9211a1fbc57f8f3906ee0a9c2c48bfb183605e436050ad885a133428550ab8cee069c49485730d1d42a6221876d08be3d5c1b28afe9e7319dc79c50a7814a3f7c8528af315da407c583866b0bee19dc34e84451eae2bfc28885c1214e2b9c84684952141429e21683bf082e0ddc84482a78ca211e43ba876b0da60a9a852c6772147128c34850a18cee1a4284fc7e5213b1bfc0b4509b8716105a84cc5f70c6a18bc1c583790d16122a3dcc6830f7139de2b58e770b862bfa84bc56b0d191ee61e48517089a0e2c3dc848aa03f19f42fa855e9fbf135427584e309ce2c1c57c8a3d95e628f4335901f1fbd28f62f68a3ca12b196482e43cb879611ea848c7490ec939de2b1856b1cee2bfa847c5630d1942361b285c321171954221845f0ede1da434c87670a4a11e42b1837706f13ce62b58f38a11312543485079913a41de3ed87831ffb04fc25942a7854e41a279cc3790a7616643628f3895bb411456e8ffd15ce0d94837c0f5063e119c44e87710fc93ff65418aed07861334264814501fe3fd607a831f1b250a9e143865108c6227407582a7057e2a0a7abc6770ad61a3a79ccfcf035a14f2580c13d1f65128625485710d19106681f8784833708347e740a5814a01a47fa8ffd08620f240cd838515e6137420c8b06870b01b42268f73070a1284245848d0d93038436444198bf23adc20e863d205e132a0cdc0a50952066c1d5869483373ff47fa80a5086212a428384cf160a1334573850d033e0d545838f5715e60f240348b010832028c51e902f014e0cdc3ef84cb00f21fc43f986350c7a1a6481b87050d1a3ce40cd4f579fea3d5c0524ffd814a3fd45808f571ffa2bca79cc5c70cd2158c2bb87d115fe11c432785251e720f5c65b4ffd86aa3ff4583506b863e22727abc06d0cf212941c28f56a0cb0d9c3a38050a0b71754330821aa09333f420d4ff5960213ac58384e309ce2be47fa8af2a08b1a74197828b0d82410e83487eca0830d946e4502f8102029a811d0071ea1408681e8786a03f1fb48038efca01f196c800c4cf0ab51c8e39186dc9fbf1b0419b8a3c9f2b3fbc25a4d9f865e1d143c2489981ba03f213bc6dd0e4609da052d001014a22647ed8d9f15e52f762e18bdc9b933e546d34899814a40047ed8af300d62c0425583550d2a2c1c2bf865d1b921a44582863f0c7a069444c842d15ce171c7ef87ed200e1b4c7dc8af90792132c57684910ca204e444e80db064203fc4eb900d839e0af27efcfdf15e5402e3f690071b4d4006052806b16023f6c2558af30d2a15fc32e86910cea2c1c2718ffd9fea2be27f7cfd9113937267f78dc89feb3bf47f7c6d70fe63f7a7f0c5c911393f7e3ef8a3c9eef0d641b28aff0baa3dda7edc67900d6129c34a8f3f0d21372633085d51b92086a7ebc42d077e105a7e9c89d1fb21f0a7e8c6750abd3f2624a86949f8f0a2c17f4f718a4a117c787c7710f3902960528f0f09aa3ef458384dd09b62bcc57c83c90cf23dc27dec4d506a93ece10e8fb292ff0f244bf4e9787923a5a7d9c319113a40cc17d4f71889a130c26584ff1ee13c3e0528b01147a17ac2898fb3160a196c10f8b070d3a0cdc3ec87f10fda1a64216825d15ce167c2db85dd13ae085c7a983bd15f2138c2678aed098618f47874fb3814a2c0451e85eb115e22ac10f8b07066e19a43ec87f10fda1a6481b9007086a10b40388ae70b8e3ecc5798fb915f20f242718aed0ca23ef457f837506ca1494799856309fe1a527dec65d0af21a3c34a863d09fe130a7dcc44b077a12c27d9c6790946139c34a8f570ac60ddc2a44fa9899a130a7d2c65b0d1d3e7e109857e9f33)) (q (ReplayFast.packedGroup 6 0x79c2a146218bee16d219fc07b02950b0e3108f7709ee0cfc5db84e71cee2dec5c984430cd63e4c5d4869d014a447c2688b5f16f60d942e186550a221fc43f786990eda41742968467050e0a240d980eb15821ac4161511f94ce447619b911b8bda1b0288cc18319f1445e331829504ba1684185433f91720cfa68cc289216d0cfe19d833f0976445a19fc621067d1ac65af89650c6e198c3588d1915821f2c50950cf8ca2433a566c3211fc10cfe5da833f15993f863288fe0a22f0c1c184863f0b521aba6eac5c31ba944561de83dea22703d4233445781d2115c00d814aa223196c346510d8cf6432a84cc0e1022d423e2d4830c9ef708747a64c378536192a3f5c495211d18863f586211ef613dc2688c370f121e1c3af876d22261e3481c87870eda1e243af84ad029a3e4c8889099014a4454880910ca22b3e4c3318293221e0d3415f82bd041e074c142801d00ca03ea888cb1b16262ccc22283bd2221444e256814d171a2dac22283bd1f262f04888c6550b860d9423383df0116059463e510da21a3dbc4e2510f8bba0972886c3110f093dee2688c371f261e2436b875f0fe63dec8868dd29a5717b4695510d8b4216dc2ee910d014a3e442c685ed14ae296c536902d1365443614d833906093dee3c3876d0f121a645c68bc116d6111432a85c306ca119c29680eb01ea06cc56a86631ef5442e2fb868307160de2884c29b06720c142d08dd2a20f06ec32b85268c43188461b50ff8b2a0bfa61bc4e721463ff2310c7eb21fe13cc25686210f1a40e436b87e50cf6432c348864d0cba30dc59f8bcb1f521e12882c3130fa5440e1498fb6a1ff12b47bbc62109ee39de19c8346986f3ddc44e85c116661e145e047eba1fe0b1c2568c3711721fac2788e770286428c2594e779642112c7fe47eb858e12b461b869f0f1a40e473b83270522050c3cb87eb043226cc880c5dd1ba539de3c3903d058e12b461b88b909e22c840848673089611ec24a867521f522e619d8e771172097287fc0a521fb1a0419e85f90d5d43ee32d8690a1f3198c12e50f7865608743f550f58b0e0bf2878c587113943ae14982bc9fcb050c17e433f867e1a047f286aea1d30a6c18250e1827e430e22284b29bab0d942964621814a18845da8dd5167e0c9c148814321d62f2c84c84b50b2a16343f58f5f1f2142661488327218537560528621186e439c5e58bb5027e2e2c6ea84d2a0873e1425a4621986e18845669042a063077c81850439656053418c813d1cb14036390873505e13fde332900c959b188461b80a5159a2edc5bd84d30ca219b434d8ff715820a24870831f01ea1c9c15a81b320861f6c7a58f910b1217a41df842d20ba2ebc84d84431725410e83590b90b6e17045098ba9044e096432e83f104d93fde32882950cbe43548218a67057e2e4c24a85ed01d6110c7c884630ed71dac3f64acd86762b347fb833114cd3fde19d8f18959b0c8418f8a1308f22b02310cacd014a188419a86bb186e0d048744dd5888a37542594acd89a6188461b80a5027e43c456686d7096a12cc2c2858d088a3e4455687ed0da641aa566c0a5186e1884269813f21e21a6c3f98f910bd22b3484c8ff6a1e3375425990a321ab128c86d4dd5866a1e3436b87070fe63e442f085ed0bd210b41df841d14e2426c0518dd50339188605290eb0c422d0419390c98522419e0a19066a14b10b41df909b8bee426a310d0eb21e202943108b8c9e73197479c5099a1324292310c44515aa194c34d813f01ea12cc3c386d70eda43543f284630cee432424a8620a1e7164425850b98ca6172485c50f1852a197c15f80eb21d629dc0528b8d0ca211147fe87890f0e40dc3b68463092a438c34a8bc721df158c22d50ed8ed61dd2875cc3706a943a609f814d1cb9439e19d90e58cea1aca86ec5370afd30de05284eb09ce30dc5da8bcb17423bf436b87f31f2217b453a50d18cee150a61bc4e709d6077427980a5186e2edc5c9904315820a2432990e121a219b486f90dd0cee2eba870c7e10fde41ac2c08f90a1bf17a485b87ef1f21410e8718baf0d2a17a42b18f910fe240dc22d8a66986f13ac27381dd09ee13cc0528c3721bd3d5e32e8f56959b2b348218b84a19b17b45384c37a19a04fc61b90e121c719dc86550e19eee42a47cd878516422a4c22587c30ca642f261bc66d186e112c5ce8b210bd20c646cf4c3789661b5c3f98f910b1e17a461b8b38a19b43347fbc13f09a6428c1df84b30dae1f943f98f910b0217842f4906b159a2ab428b86511fee372444e50cd852a432c32f863b057a0d340d9826f027e134c85183bf09661e2436b90870fe63e442c785e10bda43347fb89b2a1bf2e8c2258673027e12cc3c386d70fca4324225813f09661e2481b90cb0cee1a545e3856308b629da86ed0b720ba2ebc28890971751436e33c90caa0d7194c83550d98cba1a4286bcf9b0f0943268648ad4a1ab2b545e382890ca642da310c6210cda19c456a8bc7063e22742e08bc1212f197484b50d38cea432a868c44316f5433e2e3889ca1530a4485450cd8b920c8411e50cb8cbe1a42864c2890ca641742c1906aa18f04b408a50c5852a0c2a861c78d0dae40e43f987eb0b1e3e423c5c143186e12cc2c7878aa1831fcc7c85043888a19b41448659217a410c25850bf839e14f2821c58d0b22) (ReplayFast.packedGroup 6 0x2a403881371cf602ec0568eeb081a344237bc3b700720ae406980130016042c37c90270152257a376c01f227d0b7e00e801f2462452c37b86ed023a475406a851d0546075216dc11d00720ae400b83b507623bac7739155048a326a15ccee1040e3bcc0ff8ead03f23b2416f8de303e600746128c27248e036c15c8e3b0aa607b416d81851dc9491e77081f91d9207cc00e924703d549260c18d10a3ab11741a8914b23aa0da2923cee103fe3ab41038ef3003a07cc921856b03a9491609b91f2a4870a647db524184920fd404d523f82f639ea91ed2391cf548de2aa81eca3e347c491b523b9f9e3b228f8d21d23e148e60af9213193548de0bd8ef0a46b0d441be523387620dc2918d13f1dcd48be1d5838ca45b056464d80c7244b0fc404d522383063bc48f8c4111a210b7e77091f12446309461381f903fe081c7648ead1de60b7c91251f1a3e23b824a0c01300160eb44a0522b818e026a8f8c1ff1d5a081c7798c25184e07cc00e81f91d9207b42a9915f0cbe47c2914c1531cf5489e07081531c7548968f8915ea44703640718fb6a443031c04c521f83da3b2290ec17702e2378c0708e3aa43711741b68ee6a4330d4c1d2836c89e313c4359521787260df290ad15f022d484e0bb9211a2ba3442907c079017e026a906c3eb0135482e06c8116a41308447d3520780f62f62902c0db03e9480e005801300e14806004801100e147fe06e80fa884f0e4c21347a3a0d21e8c80a51fd87e20db28fdc6790cee0e32832c03d06a241928fcc5f706f501f603e807f0b6944fe1d8913ea38b08248e2437f86a2151c1bf407380e60f5c04a51f7826242628fac0bf013147ce01780c700e13b662e6891e881f103c20985b4848b0e3c034874b1db20f4404d423b8476161c12251f18a6a0b128f7c6dd0e720baa7c7c0e10f9107d609a80fa837f07d40d481be8eaf1d5c813800106f9311e0688f8e8fab1f546238157189d2f5e331866103a92f465eb816302ae2f428f6c25304b2032404d47938a4e1e4c3d14c0580f2029a5ebcc0502aa2f5a8f5c3af06e147a609680d901f547961f6809a97d747945eb815f17d547960b091e4a3cf004402a809aa3cb058c5e74481875212028f1c7990e820bf28f0c1330201477e17c816723bb1bfc3a151db81b603fa8ecc29d0e49475e00b809aa3ab1d3c37c40b981723d6a8e9c595096d474628a851b239f08440ea4f718b860d947b851cd8a2a14641b847918f221b72240c5170a3212041c64bdb97b6057c5f851cb80da01ac2bf47a98f1a40e417c46e18cca1ea224dc6e109351dfe177877f093942468488426a3930d4c1b851c7879210728e2c1ad03a1470e0648098a3830a7c1148304a37f150c0cd8378a37b38c464581591ad546ee2ef8258a37304d407c519f8cea467a8dbccab1d7e08d477851b5819203441fd51b3818240ba8d8c3c3099a131a1e7c649079d46be2d98229045630d28d6c44b097146ae28681a5034e46942bd8694a34b01c42be86948807128c33c91a50d2218d4201848aa34b169c2cf850d0c3618540d291a4a35317bc2b68614a34f173c87c51a58af6411a8d1d1a30d2a12a4255861fa08e187630f85990c39468e27c86949eab17447aa47338cb61cca8d0c12f022d467e19d86aea33b0e2c88591950926150c3e4820d003a3f3a8cdc7730fb51f760328114879f132c1e787dca33311342455197838645c28cac38b0d06122a61bc67b186d464e2ec82569f5f145c7d751918ada1eca61bc6a9186d463e0f582e2a31b0f2420b518b89c222ba365c5f10d951c4680487108f6b1e643da51898cf643ea8c3c6990f11461629283d923071d843ce4f6b86ea0ec47b5518189ca157a0ecc21103b145fe1d883749fb33f64259517d8526192a8bdc21905ed45e62ed90f89e8f10b47a35177842215fa7b3c3351ecd45d631f82bca2e713842455171852a0af28b7c5650a4945b608182e4a17f19ec7e247a98bb242fa398c45b03be1ea439882d485af45a409881170f9211fc16b9164a2d715f40f48070a2d3038c0729164a2cf10b41b651658d161a24325410f803a005c087844ea2c703748ab51619f5e0e328afc0e501c6192a8aec079017e029a06ac45d01aa03da8adc5990b4e0fea868d0d10afd1006200859f07f10fd61fa83e70b69456614f82290615455e09980faa2ab009c05b86d08aa31544241838ca2a713fc30d51518cca09b276cc45d06a20d9a20fced9083d382601e80391c11453e2cc85a707f94536149887c87df1a0435943e38b3e16cc12942e987c60fbc2da42e185d218fc170514b824e0354238810aa2930fac065801b0135451e81b87b4a28b039c32542b98422007406e82b9228714d40ea514181b603ea89fc53706e144f603d809aa277184c1a551398a660dc289bc07d0196026a89ac20f03a918861e3862097df00a40168bee891f11342474ef59af635ac11a8c4e8853112c2218b7c884b0e7c1cc8ef4809f10940278428a267112c2218b7e889f113c247506f8ca641ba898c63f0c92123a763c3a51d8d44be0d481bca25b092c0e9512b8b8217245034f758d520a6c7ba5129826a0402893d10f044e18dc18542c389c60b0a146c4430dc906d614681b505692f1e7ab8bc6a24b0a8418551238616448631b863f0d21447e06380a09eef04bc08c46b18bee)))) (q (q (q (ReplayFast.packedGroup 6 0x39ea059c38f07420e4c7798ee9184a309c1cc839f1dce02ec776400180e604cc00080b3240502ee89c85510c9502ce06d8e3b01b2378c060924880030004776807301b2378c06d8e3b09f6061c778400180e603646f180db1c76000477481872445000603980d91bc604841c786f91dd6034c00e847101aa3b9c1d88ef3016600043a580d91bc604841c780ba816701cc37c8eeb01aa3b9c1d88ef301b2378c2388121071e01a401c82b9002e02cc8aa86de81ab03646f18471071e0d4437b802d01b2378c09080bb80720ae429a40b380e603646f180d3003a1d4c37a810b070101ce00b8d7b01aa038471d80b30aa63bb4039845d1dce48b477740a9814e3442039c0b3015203540708e3b00e63bcc2a98eed07460b6c6bd80290572034c00b801d0e8e05640348c9b1dde48ac8ae922507a234447738037204e1b6c377874d06d603da059c0d501c238ec9148d7a815303542a98eed1af6007c122845d1dce3bbc0548e7b017602cc7758c9b075a0472054c0a9002e04bc4a092250a65091606a8d7b0e8e091424d8eea848b104477480d501c238ec0398ef30aa63bb41d182db1af60ae400b801d075a3b9c1a88159193609143a986eb07020da4163877f1dc11bae2a98eed08223ba42368ef1081a344405684fd1cf514ce6ba8c9a882303540708e3b1af605643a38c9b22ba0e9c37543e987d23bba1b4c5450a8e487a06acde3007201cc77985531dda0e8c16d8d7b00520ae4069801d08223ba423880d51cf60da4773853301521b443a5c7530dea0e0c085c10b0a8e0b1c91d43698aa63bb423880731de60e8c16d8d7b08ba0d443a58ead0a460da43a6877b093914ce2998ee59dd61be62818eee8a6701cc77985531dda0b6c2998d7a8dbf326c9128eee8a6700e41d180290572005c7779225193602dc1dcd0270efa127a06acef31dda0e8c00b815f0dbe035464d8eef077201a4912436b86d60a8c28e852303aa3ab224dc0b70a65035601482b9003e054c0af8e3b19363bbc06a811d093510466f186f91de21044688921d12bf39ec3a7c4f71ddd1be60bd8187032239ec71d91b31a211bc68178d108ddb101c20886eb9dd602c468846df82be326c77780cb23c9154e6bd84251cf61b7c91c8d7a8a6b1b448aa8533816214d2212c5011ddd0bc60ac8c9a85b71bb46bd41ed88ba3b9c77783b123f906fe15682f0811f005c053407380e63ab46bd8c25184e023c07880f50dd61bc464d81591c763bbc07080e901ce378c21282db007200a415c801d003e3094613845d24363b9c1f483711dd6147429980b7073e192c81386db0df21c240df8ec90aa607b41638687229648bc77446f1802e004c063809b0de23bb422e8ee707e23bba378c3b724891bae73d815302be38ec64d80e12426378a374c0cb07da44dc5ec411d88ba486c1f88ee6811f35ec37487471bc6023c91e40d5815202ec89e83ed1dd5023e6bd86e90e8e378c0398ead184a309c06a8e3b01d2039c0479203023a10968b28eec823b033c77580a9023a00e401482b901a60e7c81386ef06cf03dc12dc2ad1dc1023e6bd80730dd21d1c6f1836719363bbc08e80391d5a00a415c80d3003a04dc7768ee1055a03dc37786f10e161ce404781bd225e0014764825b1dd248dc16382ec84b70e544af408f8572023c813839f0a063baa128c2510b42096a1b3c11d1d5a0ae40698017002600748f980c7013204dc5ec822f1dda3b8415680f70dd61bbc37a870b225e3b247e78fb5058e15548a58ee881ab1d1c6f1811d0572005c009815919363bbc8f980c70132026c1f6922d026e08bc1e88eeb1dce3bb47708425055a0354377870b0e9e06f400283668e8f004c0708e3b02a6056473d8c9b025e47ca374c069071e0eac1da83b707623ba47758eed1dce049c16d82df1bc50b6e1db8eed07623b9c1d58ee906a20ed4775838f08e20b6c3a9921685bf00a415c801701c238ec0ac8c9b22ba026c68883d11dc901ce6bd80290572005c00980731bc6038471d82df0dd239ec09786ed0e8e056464d8eef23e6031c8ae809b07da48b41d58d1107a23bac7738ee91dcb02c48324747803e3094613913f1dce11748b48eec8ddb049477046e99af601cc36fd2271bc514d69088c9a85bf01cc6f1838f0dda3b9c1cd83991dda3bac0988435240501ce16f8ee907561bb4773807307360e647768eeb080e3bc491f8137019e480a039c2df1dd21bb477383ab1af6047401c80290572004c00e85350e8e019405486df0dd247c473d91f3019e030464d8eeb1a2201cc11781d103a60a647dd474780163e9c09b91f11cf514d616f8ee90dda3b9c1d58d7b003a3bb47e5851d0a6a07443a385310a3a11741d5811d007200a415c8017003e309461391d506d61d343bd86db1dca092404d916108d61272772cc9b016e02ac77251d580720ae400b83d10136326c1eb8eeb080e10247788d1108de02ac24d474788ba047401c80290572004c05480510e8e0dac91e806523e6033c64d83d71dd514d67e5853505320afa7e5c01d24860752772ceeb081234426bac0b71dd51d2e238811d003a0d4422e895f01aa0a8c0ea851d06d21bdc3a5495f88e21bac37bc75306f90b7e37b82df058e040c00e8fcf1ae91bde1c886ed1dcd0b7e6bd811d007200a415c82df1dda0edc77086f708ee3bc47e580130016) (ReplayFast.packedGroup 6 0x38740ae8c7aa1bf326c0aa8e3aa17b04d407e50af819601da824c565179116b62d485ad0b664122856c131022d0226044807b07f942ae22284b6a0d30afc8f48fc4a0cb03d456a4fc19f82413e3e48492a0830a7c60f830ca04f16fc12050198d3e11148344c73a35e0f3c18647778ba217cc1df8777082e01e437883fa8b2f0ef42cb879920721e2463950058cc6443c88b8c1f1f693f6e35786750646157c17d84d521553f2e36b84b49f7701ec04f4fb5852a3ed406d82be9f6b0a548b881d300d603ec15f4fa384fe174c30d4f958c5e45d27b3c32715e1020e041830a9dd309bc30e42998c920a6480284ca9dcb114c1e684c2887710ec7d14ec98c92130a74bc73d05fd367e2f984e30839094e11382529aeb307c8ac471d83be1c743eb4d2f8d42478a645c21719251abe33a86ae988f089c8744c278ba60f2480c4c25889a462a610c5df237644d412b4c1f803200740a54af3877a3e5251ec26b0ab6166431786ae8e2309cc10b87110481089600c822523d9257e049831b19151e4e2dc85650f261f5a4a0cc930e321f9a21fc43d087d1f5e2b2845a8fa30a2c1888c1a8f8f0a2c187917a8f47144c3d147978af645aa310c5170c411d5e2898d2e807b00f43ab478b8d3a42f23c0c69d21bd1dfe03291408ef7194451e40f789ba03da3aac4dd1ecd043e02f810e8e6319c4398475389b61e2a3a7c4db1b3d1d3632a90408e9701b47ed46eb8412307a1cec2910dd50dfe1ce837e815b0f3405642c389aa0b0a250c67709411d1e27190ac870b138c1c2441184221042396c211228504b6096920a8d631a14358471f841e44b2386c4e31d2d1be633487d08def19ec3e346f58d421e5a03cc07923e91bce09991408de30e948e446ef875e4732376c66515e5190e2ce86428d8f06b436346b780661ada375c21906520bda374c17702f6346a1b3c29906cd1b7e3a186d7096d1b1633a871e8d7b050425a45538cc6443a2a8c27f0e75151e7c286c08a770a4c7fb45378aea19743d945358d0a150a299c20f03a10b4e834872d05a5127606580a089371a0c29d44898cba14f2212c59f0839104629b81d487f3032403b43ed818640ba1f4c5a90b6610821cbc0cb07da44f21cac17f19a90e0e33c84928703084c623437d8112021c2da40d181a2084c309828486d71b140f54367852e008a1a8c5f3077e17442da42f1986a0b7e0a2802285ab0a4416a904f05ed0b6e35486bc8573030c67e425ba0d60a2485742458c6a18f434841ed891a19e43eb848a823b179c13440f781ee3d9a085c2951f6d03de38387f51f2103962b6869480e701cc1fb40d585360ce43dc40d387f20ff42eb91c881770a6c61040b38b7245ba058c62f0c7e0afa056c01b003e114c0a484c8815718dc17240a986220be204ec0c700ef01ec04c40738bbe0264200400783763ab2002c41f1d8e48641df85f7083900060008eed00e6378c06c8d7b01c238ec7778501245100060398de301b235ec0708e3b000201bc00f809d000a3bbc08e82f0800b00140038ee908da3bc40398de301b235ec0708e3b02a6257a003c00508d60b6c0398de301b235ec014800100de0ae4069801f071a17dc03b80bb1a2200dc81380070dde0d9c75640778002019c00b80771dd602c40544077881234440398de30dda3bc4070818b1c75001616d80731bc603646bd800101a602740028ef3042201dc7568ee11dda0ab405580f70de61e0424e40ab800a3bcc03b8eed00e6378c06c8d7b01c238ec00f81ed05e100160028ee700e6378c06c8d7b01c238ec0008067002e056436f4005800a3ba40398de301c238ec05584891de202ec1b540ab81563bb40398de301b235ec22e801f000201bc0028ee9071a17dc0398de301b235ec6128c2723f6457c003865f1d5a096c55340ab8ac6001477480731bc603646bd800100de007c6128c27090a3b841c691fb0bee457c1bd80d70cba197c1048ee71d5a148c1568ab4813b01cc6f180e301ca0004037801f01663bac04e8ef3073a459c773409d803e01cc6f180e501c602cc77582db01b235ec0708e3b0002019c15c80d3002e08341088ec91d5a3b8415680771dda091407b86ef0e1644bc11781590736326c77383eb013901de0398de301c603946128c2722c900160398de301c603946128c27000a0e541cb8eed22ca3bca002c2db00e6378c06c8d7b01c238ec0008067002e0014764820902a6056473d8eef193648b43748ee71dd60b7c22e84251dd900160008067002e0014054400780e6378c06c8d7b01c238ec0ac810b193500160398de3007a0b6c06c8d7b00520ae4003800506fa1d4c36880ad01623b9473d4007807a0b6c0398de301b235ec01480e11c76000403382b9002e001c1c1837d0a8e0d447798ee704223ab477080770dba1c3406a82f080ef00040338017016202ac1c0400780e6378c0708e3b00ee00f416d80d91af600a400080670572034c00b87550ea6001c3688351016202ac77383819dd6483464d42db80e6378c06c82da86d7062c6884369a3f20e32124c0e922890916000806f003e117490d83e91dcd048612485b4821700040338017184a309c04c92411ddd0356156912f045e0262039c0731cf602ec68881910e9e3bc205dc00100ce023a039c00100ce05bc71d921d0de1000603980db01b238ec6f1800102de)) (q (ReplayFast.packedGroup 6 0x2ca40a6813f1cdd4b4e1ac836503322cc2968c67b0d214a4694889e4a59f27943e58b10a59b1f2c4f252cb8ac6441a964c1af1f9d4b1e226870ca58b046408a867922bd0e661de85cb01260f741cc9114a58704cc07c52c185420c3295fcbdd06ca460a04fc09f1f7608ac18552bd877a1e6267ac15f19e9410611490409f571a9c7d54d9f8866367a087c057021d375632a8dd4a4bf19a492f448f89c2123a927c5d1249d2f7632a8bdca20f1714883425b8ca6096a95dc3bd23094ae618883151391215e42b8ea28437139426792b70436409431785a723014ade27285990b3e3d568c0863d09853aa635985610c5e3aa27a8c44521e622742c1858520ba1e1c7a843c188720ff4200914f078248cc7aa52b58c363e8c8e152b3888a164a958c42f082d4abe10882baa06b172481a50df841e0d32841c44508862e5a2b4c5d521bd0a962b482a48db31b647ae4c1b89c211341e48f65232a13fc84d46cb85220c9c60d4593864e164a274c29121050dbe27486ca86a70d4c1b744b98e7a401c25c52ad8be6106a87fc1611a8102a60a080a8897343fc25c52ab8792138c265500ba0161b02954c10914154a9e26d8e58a54b139c28352a3862a0c444e252a189ba2e5294fc27f252d4a760a09138a53717cc7aa509da13a1d0a94cc31114694a5e2e9905089271a0c1c5849286930d041a4529581be0d32949c4390c394a4613f834ca28f144c8a3845aa51f0d041a351fd8a220d948fe50a589ce42928c9c22723254a1618d821704e63fa2332c13f227d14f62e686650a79409e10e8315012609cc17b86d9204d47260498ca4847f085c139823e87e3073c37683f104a14096942821a856703d418882b28b270a4434f81430b26472481243f389de0f241f98eb6a51b174c30b528b8e2e0bda81ac3170e2e40d292ecacd027e49743ed528980ca0a123c5c4db0f1612ca943c38706ad4a1631a84c2873b0c541ce5283803a0522628c0f518a143ce3f087db20ba1e0c8795281a2be046a829c73d0da643c417b46f58dea414c22d527f8632487a8e9c44322f61fba812d1d305fd408608484d9027e409481084b28b270c9c14881430b2549f626d84b28eef10bc3bb527b8d0a08260d68208a4f31adc173507d8b7209cc883907d192549de03d922aa4eb0a2c15a42bf86720afa939c1d71ed941fe0dd910720fe0ad28ecc28b043206ec17e91d905693ba604983650b8a1a643af908717ba0f847f4856308463ba26b5c1bb063635aa7b7c13d1ede47768ee816aa4e311347ba437d86fa0522937c4db20164472936c6d70fe64472935c5dd04d512c682e8787096149a62318f8b0961198e331855aa4cf0a743ca42e385260b8a7a6c1431e9a1d0c81c86d70fce22742c290aaa4cb16a412b526381ea3ed63f0876d08c50dae0c08166857f11e414d86eb0d7218bc34291c1060e3ed42d082bf06d647a417052618ba6095a92fc5e920291bae06a829b1f8a0b8c8f486eaa4bb1e0c8614f7b82863e6c7bd525ba4721f827f2c29d1fc9496606687a784160a12340c681067a1e9a7bdc32b1ef51ef681987bc8a7b437c29e525782763d828dfc38b0d0617dc8df525583be4052929d00721e51e9634287a4841308240f55251828e05147fc4eb789de3ada749cd251bfe05dc749524f885e49361df83faa497059463643af875e0dd286fc035006609b229ed0df0a7949262b1910a8e9b11143a6524787860ff2920c76d08bd462e3ed8783227e11143f0876d0fc61d7c8c59114a47f16ac325521f8522194490f523d87460ee214cc297053148ee0a084b6a473194434d844322f548de1e484c6a43f110c90f448f894619e42475231822e0b92916c0f5111148a626c8b24a44f0e6c1dc43798cee0de2912c49508c51a4e31b863f0d25488e0c18d34a43f19cc68451f1853a1e0c222814123e1487602180450a85486e1de83dca427077c3d7521185360c32906c029005a119a8bdc51322f5475e03291d6a417037407f52038792138c2634ec98792138c76445fd86ca195428883bd0b7a1a643af879917ba17f41ec50eb8cbe43aa8c1d183222947f622f87710f751bae37582baa3f7113432551f589c246628f9c13b05f947c625b859505f547b62ca82fca3cb050489f4e879d0e057c6c651e3802e03ea896cd7b225a313a8eac783096d472639f84b70b2241728c5c15908cd45ee337905c8b271a843c3878d20ba40e42c982fea2eb0ebc1b64e85877a3a128b7c59f0b6609628a2c3bf2289459e20083a501a54546019802f04a11b7e2228143077a1b7c7a6453da2a2459c29e516b8036007c0a451698dda1b848b3c3b106d9458621683bf07f9054600f81509f5717447d551558dfe05aa169c51305a53fa604985cb04813a167f4913e9b9b364c654815f1d1533fe6e6819119fd370e67b8dc503223a3267ac1651d15334e6808dcf03223a8a1caccd3072a37f2669c17b02ee348a374c6e91d0a370c0c88cf48dd31ba46fa817f19a5452e69c8d65032232fa70fc15b1c3d431611390c4a28b10b420e5143a35e0f3c18543f38c7a132a1f2c3e507e616d2169c1df05a544fe2229139877a12da89bc07d013544d6612814aa25f47b403d8258a25b032405051178b32169c1fb510f8cee0dea874cd211d1605dc6fd50df838e008a7ffd0df1cf5387600d8ffe98f7) (ReplayFast.packedGroup 6 0x26844d2865f052a450c0a291711f6e45048ab834d00da01ac0328135128a0a1487181cf1f3d05a66128b6b02d22e3432f8ad523061f8c34c84a30d2a19742b18bdd178105a66128b6b0b8e113423589a1134a1a9c25684d5088e0f247b084df027605140a38b8d0f1e3fe432887491ce20d3c1c3835706b211247ba889d0fc61f943af86ff1f821ee4513809307b605a490b81811e253f0631f8fc09eeb0c8418f8a2708f22b52224c301089139c64d289a11ff2008c14f84498cf2192a223c44d07470ce47ba925118e5024697b8b3f1f7a2d0497a84cd09ba2c847b0813b012243547d4409189ba2c8458d8b1311b6235c0488a93011a2ccc0dbc4a30cf24362048c4dd21aa2c82046c0f523061f9437f816b011a02440b387e10eda1f8c34c86510b8e0d944f28dd520de11a410083a3036e111c22481291ce14bd67de8b411eca4bd297cc5df1e8d4bde7de8b41258e4bd626e8b20a18f29840ef8b9c88a73fe4353865f0c96114c8cb8022a13b0cbc88e8f5f1be1036606c90c69e530c54049909d15b902e610180b881530a2c0544add862a2b7278ecf1d1b26117479452f3877e10b420d52f186764bbe27590e4a0e717ac83950f5a1ea41aa976c5c9064222728aac0f5012645543f2521f8652487a6d1c0f51b4542c6053902f21614bae0b88d268bf317e421052e98b1e1b0289cc7db0f0644e2973c0f525cb0d946c652e3851603d48eed1dd05f94b86145865325154b7e14e84e8a47f1a9c91f84caa5bb19a436052d783ce14d284ac44521292b9e188814115cd3ba6225929c87c3087477443db87c216141ed521b8b8e486a96ac7e30d32441a969c3170b9208643a187e50282227431282fca59f19ac26e86c0a0e70c9427481df20e6099a15ec65f0d8e0af2966c21103a54ade14f822906194ad632f9170a563197c15e42b78ca60c6c56680f50fc21c9c15b509fa13e42e2948c7831e9612d4259858d0c4e1b028fdcc1f03ad472632c919d81ea0ad28c5c0ff23b644928c1c5c720d5460614a8ff6a2e71a9c8fd50f1a06e497a3a2c62b0c4e0cb43a28df087df0cf41f750e1877e4ac21b9c6f106e60dd400d80690862029c20f50d38ba210e482dc3c3099a0fda67dc21719f5413e2d983f698ff31fc0b08c529fc7068c04881689d0f3a1c6524fb98b86024c95f4b6f89b613745b7423d8be6105a05ac243016a08f27d0c6350c5e45ca7a9c5ed043a0cb436087ed0e7a04f417d4f338792367a774c32b05f533ee5668cfb0fc53b660a6913d044e095a264c4cb09ee132275bc4d30a0d08c62ca823099f70c847744b3d86ca170488a918b113a05740b2913f1f162c7a59dc2171ea52ce619782fa8d63124c1c5909b0d62044c1e34b3182860c647d04b2988360ae439d4b1f888a0d942334b1986ca47223bbc5510eed2c461b291831ba91c2e3858736960318d4317904f09152b6e34e82911f123f8a548c4d91f71292e1958b0093cb2f74836889c91ab1cf436990f105f51ef6566813d0f7923461e484ca919f17dc8ce47979e8a13dc8a14791805200b423446eb86721baa2edc5d10ba627ca2a3c4d70a8e1f0a2afc4e3115d1496036806b0afe1a521e2c0f116760f141b7c36f166210f62ba8ed886df087c59e836f086614921b7c43d0abe279413f836e8a4b234446a84d509ba46ac2518b1e86df2354468836f069a13dc2818501235510f610f8b3d0a4a2b6c336843c8abf03c459d8acd163114960788b3b06de234446a867b0a4a13dc27991a32196158c548855f0ea21f8485c92908abf2c648838bdd13ca1544588452591a223542928433235514961b788d111aa140425484ab208e0d3221eca4b0fb63d2c88e436f81e22cec1b783c58bb62ce21b7c36f1522435458f88d111aa0f143628b3d09ba10f428591ab034a069c49484a90afa187a21ecb19087210f458892d325aa3ccc056836c878b2ca41b78a9111a223548d185630aea2cc429283c509fa13e4309834b21a644341a0452581e22cec58c85d10ba62c444f28bdd20da2b321e2c0f116762c641e287510fc22b344f2827f20a10f1658c80f1167619442928bdd06b22c4420083f70b4e0f1495a436f81e22cec46888d5063e157c3c88b3906de2cf4594906b0fb63d2c219879714961354467866722391e5e28591ab034a069c25487970c3d233e0788b3b0f222ce4594906b0fb63d2c18f836f167a135446784e1163e19ac88e8a4a965303c459d85c70b92170458889e5166210e413f88d38aea1872467cb1901ea0a8c0788b3b1652053409f90c31aaa1b5c89487e519f641ac2e08b3086df2c640788b3b0ca21a6c33a85f10d8a0dbc340918109aa2c7c56d8b29051219cc7a8479181e22cec2edc6cd043e2cf22afc0f116762c642cc85b720d61f6c3c185db16721b3459e8675256e157c59484d521c1176e58c85d10b9a174c58892cd166108c611883de81e31e4454880f104d603c482d8b311632176c2ee92ce8f2303c4331421b8cea3ada078c21b1632234c46784d1099e2c4459484451b4e0ef43c487870d321d7c3b68f93166219541b285c30e9a4b5c5ee911508ce0f6410083a3012203c430087910acd4b5e6d391871ba9086e10d8b3d09ba136c58f92c71651086e10d92d716514b6e20b83a987520e3296cc27f24c13f4e09f8fd2a5af13647c38b1ea5ab))) (q (q (ReplayFast.packedGroup 6 0xe9601b8ce31c1210241d28e19186615521d2c3a5081e095463580bf006e338c01d8de1041a14bc2988e051bae0f5c40682351bd6030c1424555881e0954635882f012624221d2c40f04aa31ac01d8de11c121adc2098dd71c3230cc4bc89090a460e941a98e04881f095463580bf0076378470485df0ba617642098e19081e0e946198908881f02fc2ec85df006e338c70483531c0a1024704803b1bc202fc2e985d9082638642ef825518d630cc1eb890884ab02fc01d8de11c12103c2ef824f0ba617646eb84131c3230cc12a8978882708341d585550afd103e01b807919c50e961d383a51c1a0f5c70242558a46031670283a506a502fe01b8ce30826031405f8c6b018637ac033803b1bc238242078fcf03de1b1c0d785570aaa375c12a8e190c32156611a8c33105d103e01b8ce31c122ffc5fe840f006e338c20980c3007637842ac80c500ce38242d481af03d6155470c86191866216c19c833d11b6268c1c588ad0cd625322acc41300ce00ec6f08e09188e06bc2ae855903d5311e01b8ce31c122ffc5fe840e8abb00dc6718413018637ac70080c5017e31ac033803b1bc238245fe85a90b6606bc2ae81eb0aaa386430c8c3310b6268c1968fc511b63ec441791c5046a375a209c03719c638245ff8bfd082633f2619c03719c63824300840988123832618c26104e909de30283a104ed30a6894865f23fd305612382a698130ab46cb4bf58ce2451a278c33d09e12fc691784168e1f302c0a98bf08a371c3c28d4bed8886119a387c6ef0e1d2f7e0c88bf68e6f04bc84c470fa39a0ec4682461780da03ea28dcc310c2e2fb48f4870f1812146c60a84f71866061c5fa470f8a36305430b86f317d9146e30b8bed23d22fd430b8bed02de05dc604851b17bd1afe8f1809883c3047c16681e105de1c3c39b451b807e146a30bc6170c7618cc61885010d21185e60a816118510bb6176870b037907860fc82cd03c1041e2d1859b0d7e041c30b4a218bca17a45104c1b86460d1228dc0310a36146404080db00452eee2dd85c117812cee148821925152906106868e944b269456b8319152d269618f8311168526769028690931729041938a508e1b1954386494596122a1c1898ae092032e240ef8af08f1f441c93387c68e8f032438dd20101311c4e41b8839069d1c362e089e48d7f145c28d86be8dd708340f546bf850207aa33ec63b0c661a422fcd049178517d6337854a820f0834083453980d2019c2bf453584063aaa26fc5f7071614d2224c2ab055a3af2223d0651719109610b907c8747128c888438595ae03d45c7437f8766412a1bcc08b02d50dd6389871a86e7166421243698636220a1a7c57b0afa01c2182c42d083d089601f80452101078e1e485f8839f17cc022803f077e40a20e3c5f50cfa48720b4c56d06f102462e48b3a811b00cc904404f9f7a0244027808d02d2071c26e8ba0838f13544bf41c586ca32920b4c4d512fe2f2a046c08d179626844d2844d09aa196c1d186791342269422686a709aa3d840a281471ff2071c325408d984a113426a86bf011a4b1c4ce83c91ec20e140a281471ff205a418181e3038a0dd42ec912f0a7249c40e741c59ec2051c60d8bc507922e2c6128b69133a113426a928705e20c148ed8ad301ea07145df83651b1a089406a8c53014a29d40b181df1abe35dc1a186c704a10896907922b198e05fc6af41c58bb2071411243058cbe465a0f1c4d5258e3d841e48c2516d228947dd80930672078c32f81ce83c72e2c8ed8ad31b92073607a8c4e82d33d840a381450792267422691c100460e1c0e681690b520fa420b80c5216107361138c47038e0c120b4cc2516d228947dd80930d722e2c8ed8c5115a502363868998809f02447de8169009e073434386eb183630940e6868709aa123c251804123320f247b08385070e04ec0a3834f011a241c0f1434f8d0e22040f1c2f10672111c0f18f3f0d290236343919906ee0c7c1a78b851312261c4c5808d088e19745dd435783b61bda1a7d1830dee1f8c0ed90f0839f113426581450cf2123c4808114839b306c7b08145091e1d2c08a41c7853e3e047e0404f9f7a02440b484dd01223ef41a7814516e6073c02780ff1fea2ada027cfbd012205a41e484d5039e130c31e86490c6a0d3c0a284df0892051c7728357039a2d5c2168b5700462dcc328917108a63c8c0d981ad038e28240278ed722562e6497687650fc61d2434c85270a5a158c1ac837f00e63c840348368839b02447de81690892137c1a783c909aa073c26186490c7a0d5c31a814503990d5e0a381450642114c50441cd839a45c20e7cfbd012205a41a78147028a04ec1e484cd097a2d5c2e38747014a12443c782950cbe2d5c5b984df089213548b881b3039a0c8450481cf03862e641b980231baa0d5c3ca837707121dcc5ce90c724bd07360d985c716e6194444e87e30d3237547db8b992282455c7fb834d039a4a223c7cb73027603fc55b906b01ea0c7c3f286ff02ce05ec69d47478b8e2dcc32886ab01aa0afc6e48a09156e455444e44df89ba252a1a7c34f02d1112626e894e869f135426e894b129e450a0b4c4d5134a26848a184d502d22e8c1a78ad5171a194409d91db063e03d422480d5144e4bb43f286ff02ce05ac0cf80930e8e2daa224c31f014a12440848d3a869f) (ReplayFast.packedGroup 6 0x17403082850aaa25f4146890d11b6220c02f8031001600d415288df01aa22cc498835d06ca03d408a8d3f091e1ca21aec90d006200d449884d310450a96007805d0bf6018400382850aaa25f4146890d11b6220c0078031006a0c449738930851b0174030828504db00bc01980350bbe45bc21683fa800f003c146890d04da25f4017803304a220c413982a51096220c1b48006854b00c4017800b0012237c18a8d7b193605640a48e3a851b003c46d828d22a220c2146c00f110616f42f2869d005e00cc01a827306d24a14049871919122f5464e87110f8a06ec1e9860912fa158c59d41b5851a236c0da428f8522409a146c5fb00ba01848808284836b06d48a88255001e00c401a895f10021b0c2dc86571026202c07a8365101a35f426786030c0e4aec40d41b584e6095401780350d8606d414681bb10e214c4436428d806200bc43c892511f603d40498c4c836b00c40178033191235a40498c3311d103ce1548c08801f1b340074025805e00cc11391ba801f009449680f30b8e0f4401286ab036a003c492905903d2212c32788950ba622fc4a6881280a70c742e3851100a506d607985c7004a1aac34e8035108e21c42f6819903d224942e985111026085c18e8053837606d47ac90b90fc6421c0298798836b1d443f090b880a70f54121400f80a6002c004800f0a7905a62f7816881e70094355892d03d217444744025851a009407986ab03d2174c2e880350332194482c883d1146223c67d880281e7009414686ab03d2174c01a8199001a0184079828f0cf606d4410885110f242e43ed829d0f9a232c14d86f7054a07ac25180e4836b00d40cc86ab03d2174c079828f0ca206d41b2867b0d5607a42e985b70ca22ffc3ff831f113a27943f087db0ac61db414e87b30d2a18dc24a84a30ef60a943e688c0854b017c005833924610a3e451880317fe219a0dac8f5107503ce35581e90ba6174401a819915da23ea03ac05d0012029c6cf40518b9a0a92012c36f0fb60a743f087270fc6421c34c88590bda0a3445587fd0ca21a74012800d00c2416444087cd11b2035441685c9042e0c7429f85110376441c7ac8c930f32090c05a820506c60d7403a86f703d615142b387ab0f5a014407982b5036a0a3c367453f851a22ac82c888115e60dbc3ed829d10b20a3445587cd11b203544168bff12ee0034019803500c21bdc0f5865d0ad614fa3e6c32d22090dbe14688ab0ca24164440836f0b8e42e444e882d0626035446c436f851a22ac82c888115e617041b78acd10590dbe42c80d511b2087419682d386264b82146c28d10b217b419982d30cda00c401987cd0fb63d2c14e86c1009e44141b747cd851a00c40198acd105a15544bb85c120d60dbe15d8880851b0b4c41f8333051a0dbc148821d0ca21aac0f485b70ba64a2c3d1c03100660aec616436f80c200341638fcf0d5600bc01a819920f607a486988cb06de174c45d836503be201c0498c94851b00bc01987cd10960b4c030800d058e3f3c02f800b006a066408a828d104225cc43c848f051224fc92d90b8851b1aac0f485d105a619b4328869d0a221e8c43a886d063a123c14488ef051a3e723d1c2d3107e17b4336869d06ca018400682c71f9e194401a848f12960a2448488151052110c0ef87a323fa11c46ed494b8ca223d667d8800907f19443558035033207a486988510b6e174c42083650ffe24244a6883b109620fa152c033006a0a9243ac5d10ba6202a169c8db0d56017c02e803500c2018c169896510ea06640f4895d0ba2174c47a8bff10350b4e46d866d0d560b4c144883b110207a42e8926f10d90b4e22288db0cda1944355869d006a0b4c41d88810bda06640f488790b6e17442e9851110da20041de82170f690b4e222866d0ca21a744a590b905a620b42aa89770a22170412d42d3a1721114030800d058e3f3c33686510d561a740188035033207a42db85d10ba6227440587ff105220841b2833303be0b4c1558d769297018400682c71f9e19b434e87e121e642dc3d484d712e600344a591bf131125ce01a819920f625ca623c2890f5130ce07a886c97ff0d944844bfd81ea220259dc65d0a7d2bce4bb890704db19741364aed806200cc4368f6d10152b6e32f868e92bf20c412a882084db00cc01a85d704d9155601980350aa9253619483171675242685c906d1eb123f62e5902c91b700c401982ba90b700d44be8199133120a6416907b105120be3368ada901b00c401a880d10470d946d1480d806200bc410809301ea315a3d4c51120bd1e9e0dd895e8d8f08dc75746619ac232040ac8e2a8c33171c57946118316060c6e8460d9a06061c66745699ce60abc741455d9c4644646e345598f5212ca2abc31b028247622aac65d15d914c61b28093193914be6278d5d02aa3532207c6551ee10e9614586590b8e0e92204c6870cbe0a4c8b9436b827a0dac3e843a586261c5c17c42558cc215a2062c5cf099e09aa05fc03b006e38246f08ce3017e0954635840f018a17442eb86b70826375c70c83530ab237aa1a9c0c30f4d031605f8e09074a173406283531c1a00ec6f0840f017e0e942e686b71bae095463583d7101a23f411a85231bd6183c70c43538076378420780bf074a173435b8dd704aa31ac70483a70c2218341a98deb1c32381411a85231045)) (q (ReplayFast.packedGroup 6 0x1c310444f800e113a388c0071f2d1b8e00389528dbb001c49446d9800e321a365c007208d1a360038f44878f001c1e34683800e400a33fc007186919260038fa68047001c0114071800e01c2320c5ed0a8d03ce39c80f28c5b08dc1198c8c83df07bc10686948c47191431e86410c6a4a022fecbd704b90ece00383b32075176e18f909e8b9b195459e45bf8d363d42257c65f095d11d62f384748b7b3e4c80245b18d3e42522d6c3312061155e32b855686bb08641ae41e183f20782048c69b0121165e3248fc08463161c11845478cd6151a2b5c651256511863288a4a87a719cc23042558b620f4a043c08704a9159e320806089e319fc27845558bda1d122a2c655163d14fe2e18b1089df136484542b38cb20aca1b4c30f06d10e461c8923483c713bc0f1453d8b9a176a16dc65f05b502fe01c80be8a63197c3964135826a1a52257c29320d111d62df871084b71a6c12d43c18ba20f02234c3151edd1186225902087ab19447a643d38b4216b21cec69f1d090e0e2f1871c86df1a0c46742b385160aca1b4c65723b10d8e34f85fc864b001c1db821320ad0c7612583f885ff0c6c54742df86321b2a160c0f701490a9609e83e0851b05c467041f783ee1c8c6184271808a0104226838284db10b47eb841f22ba453a135cda7230e2f7212ac00704520b7a116d29b0e7610bc2e883bf0be6146428b851b245e0d6420d924f236a30120f4c0e10fba40ba0dac65f05810546222866d0bca0ca480c862d0f6a1fb481c86c1095e0bfa079c027016e1b72078c5cb0282086474240639b3a33140c88d3c80c304d4614405f970606ec32b85c505160864187805f220e41fc3ca879f053a1c6417e81590485017e02f8b83171e42e41878219051606ec32b85c50fc61f843ed90870e4e0a7412182b502b20bf202fc563061e086414586a1170606ec2e2865b0f662bc402f86670cf219dc5bb8b8914be13a419289010bd61d0439f82d5206e1ea423a901480bf1cbc96f8a5e80bb006c0a8405380f644d489e40518cb6158c2b2868d0cee03c201ac4690c461182019c00700e2084c34740318ca23fbc855402f8b3216a412c402598da003662d81771879001e46d8006801716cc1fd400984e6322a003c00d00a2001c10f89a9004a20dc85c8007043e219400488e500160032012c007043e0024472800d000e09b4489802500a2001c8c189a8804b001c432800b80a226a43ed829d06564412004c0070016087c4d08009000e2194137827322a220da004c051000e087c4d48865001a017c02e802f006a01840318009122610b41df802507f620dc2eb831d042e42e44a089848013001c10f80511352002c4d085bb0d3621942f3800d005e00d40049151106e0c7410b8c231dce326c1ea90090fb642e2004c3d1000e002c10f80511352003402f805d00c2018c1428555130a002418f8031006600d47808eb9055a3632006c007043e2222005c051000e00bc01980350f9e06640f4859900162224441880110f21a048cf864f10ce40d4434400b80a207a42e88599006a066401780330f9e001c006800b00a626a4418919f061e237a029c0070f460c74403919f106d003601780330f9e001c340883713061e9c489400b80a207a42e88035033200bc01987cf001a01847e7907b001622cc41e88031146223c453869b042e17ac029400b80c200347e7907b006a066401780330f9e0144005885f106225f4849898e80170a24030800d1f9e41ec02881e90b3200d40cc802f00661f3c2fd80070d36002c41b87ff105220848cf81df04e23a9c2918ed2801701840068fcf00a207a42cc80350332001c02f805d005e00cc031800b130a25cc428919f03be232c6488ea7046a03ca005c03300c200347e781bb00be002c08a8eb081e70874839407581e63c241578d8a80a301442e7891f00ea1b0c003821f1226170c02885cf04d6133c4b681b50caa017c02e8563257e2f74049879d0e261dc42a9922d163d06d600381b480a3001c02881b5843e24d2028c0750d86001c02e8061043e219448989a1220220dc142827300a101d612a800700be01740308063043e2612028c02f006a14c2007c69f0b2d0026003891306ca24d2003c009001e24c40288009001e06d448683bd12d20eec0038075133101460078009000e2664017803300a21f3c4184051801e00240da890d045a0d942e180071332014442f85ed0d3a085c3cc86e30e821d447ac888320b2212c459839d11bd08b600780070012216a0e2c5f30866138c8c640518a22144c4be8051131d06d60078009000e26640178035249d002600380090e664404416400984aa00bc01a8009036a25dc92788fa836b00240178035036a24b492788e8836b00240188033036a241c8bc888117fa35aa0dac22f005e00d48d3924f15d900262e581b5042e08bc2f682550d461a74018802f00120034049828d05e60cb411681c512ee24942e791a710f21f1c07a8741179e2f343cc83bb202d071618a8093005e00d41ae82a5234e0714496435d862a06ec36c87c6854b0c54049802f006a0714438428d81260a34152835d0e6622021aec02f00661e9a152c255006200bc492887901ea0c6c627428da34e212c46c41b58e662162003c00f000e217c12a910111b61b0c42887ff1076211c3e58840800f06d400785fb000e) (ReplayFast.packedGroup 6 0x248c0158029009a24f4221904511921bdc19c80d5238a0b940968d70809b00b401481ed0d2e1bc42a08da4809717a4334804b11420134886869510ee158c26e84db127a256c0238c2506ee23e42a4919b2305012e025804d8946137449e404b8096136c4ad404b858e009c016802909ba24f40238c25091e3d8490c80d901c2314c08a806500a501263348651009217a43348ff10a7e1522024c02d00521254251893d08863f748768464808f19e48fa403d83860dfc21b82d70a52170c3bd879d0ec21d443f087710f2a1dcc3278027005a0f7c1ed858d007a246486a918310dd00f60238049009a012c01680290f22119c24f86270efa1d6401e842b0aca1522294c64f0b861dec3ce877106ae224c1bf821f0c9e170c3bd879d0ee20d5c3ca8f4b126617a4235c4dd1f210d5e016802917d90b5e10f84370c9e170c3bd879d0ec21dc4294879f0e561e543b983d1005a00a42af8bed08d6193c28e87f9126617a41ab84ab09520ebc16b81db0fd2152c49585630866187a16bc67b005a146c37b88bd0baa21bc32f8293229a1ecc17382d7025a2fba1abd10d06ad157e294855f126624642f484a321aa0d5e34a886f0ac617542a583571179157e0238049009a012c013802d07be1e442c68495093e1a543be8563007a1522294c6270cd2087c9068932886f03c429488b1086e195449744378b8600ac016852d0f3a1dc42af8437125d157e2e1802d005614b442e87950ee6116c29fc5630d2914a60788027005624bc29f8dd50caa259c3ca879d1e961dcc3b884370a52269c27283ee8a531a542b1867b0d2203c442e86f906ee1f7c7d08950886f00b4014849509461194221895083870dfc07881c31216217421b84d5043e269c334855f132e16e429487951e961dcc3ec87d70fd20cb445881db0dee23722afc6430ba210e442e821f134e00b428d8337077e1cec94d85f30572158c3ab4437886e14ae10f89a6886f217421b89670a3a14ac4a884a321aa00b4014869703da150437884db1b4914ae42e851d005a1f7c3f88699125e19543bb80b3132d10de21b89a7184a25443ef84e30fde1db43f88699005600b401488af125e18d4220863d0caa11943f5852a886f00ac27290e50d8a0cf44978997116219543c941c386fe00b401485c10c9e1dec3ca879d1e961dc43a281c30dda10dc24a84a308ca11042218939115e139426a871e886f1704327877b0f3a1dc43a887e10e3a1bb43ca87731e960dfc01680290abe10dc28384d50d7230942728bed0e3f21244ab866922391ae6376802d00521ae238ec6ed005a00a426686b9913a2fb418f893921aa21ca2afc51d06fe1ae434a82451f3e15fc10682110e3a157c426471d8d2a158c122845b0e3a157c44d471d804e00ac014867b221a1a4431b82e70a82312c6b38d6922ba098466046b98872143c0d381a50e3a00543fd837121a5070e2e0877b0ea21f84327889d0f2a1e0c35c851d06324bb4835886f06fe009c42288bd1022431406a810b256a224c3798e790386077c1a6871f192d1ae6266889d123a0c64976906b117a204443790c5044e435435c813b12320cec3e189328e8b17043bd87510fc21e743b8864f11ce00b40148bed11da4354835886a8dab0c6415245d5805600a4189927481e3403c2ea80f11f26256a078d00f0baa1b54880865b0a261a7c3a28799234e3e4c2de881f12ea248c46485e301e11e667c988768e8b1d147c989228e8b0ef4013802d0cb21bb43b7875f07be16dc12e46d58d863e4c47c45d5a2021b0c2ea85c30b8a20222ead00f2202009c01585d50daa206429f88108dab1754807873300561d1448e86d50f960c5443985bd11891d16013802b005a445429f875d12561d4429445d5a01e1b0c4798733120a239c29486551e1e1bb2294c02b005a1594294437f86fe26342ea900f12c11bf6015802d0cae14b22eac4ad06fe26342ea86fd078a1d14413831b0b7a21ea3a2c37f2202263237ec37f131a0c5418888270aa621ea2eac37f131a1bf4493865512e2175432c90f910f51bf60138029027e05ac37e876d124e1bb6222920c86ff009c016837f130e1e6447f85c70dda25841de83df0eba1d443bd843d12e11bb649383c90f3223fc2e3874506fe261c2f98027005600b40148651113a1f8c3f086990ebe421c3b687270a5a0f6c1ef846717da25c421185950c56250c12182b509da209c43d841724321bb23ccc745004e00b4014879912c2249c32887a30e7e1d0c3b686ff17da05ac92b89428f471e644b0837f130e00b428d87a30b92209c42a8c27078a1d1415247a3924e19441bf89870be600b428d879912c23eac10a8745004e00ac014889d0fc61f843ed90870eda0a74121846717da209c3158943184e3d848f983c48f33249c3a2837f130e1944222920d0eda1f847f08551104d1e5e3288445241a1dbc3af8027005a171c88a477b805600b4327852c8e8b1d1419088268e8b0dfc4c385d304fe0dfc8288986847f009c015823e86ff1b3410f8992800f001c1bf434f800e0d3a229c00708a51ce60038c728d63001c358461f800e187a397c0070f2d1cb600391428877001c21d4299800e0a6221fc007087d0d9e003836685e3001c1784729800e46ba391c00723550e0600383808e3b001c8d24403800e100a389c00723450f3e00383ce8c43))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283c1168a1d038a039406289e30672275410f8a1f136217b426d8f910fda401c1168a1d043e287c26d89fd1b4e1b344f98777143508b610f8a1f01ca03144f1833913aa19b426d89b10bda0c8c36189f3201627f20e2c4e7043e287c06289e301ca26c42f6833913aa041c50784db1f221fb480387ef207a19b43548a071522112c08489f308fa0ddc0e281eb8d9a286a0e2c5f30a7a08b439d82b925e5041e27180c513c6209439640c5820e071450e821f143e0f7c0628a0e838b041c17980e5043e209425881c50626270c1a6828305020d0436e910c838b209410f8a1f020e12c4072832303d627544fe89b10bda08741ea8a0f038a197c4e187cd20721fd49678a07091e128c27081110d2a14342be843e838b087c50f89b10bda27f433d91910f661a4450c8563092a128c50384dd08861de41bb81c483d703941918402820f041c50d41b58a52198a083c1070fda1cf40728323043e287c3668a1d07be1f4450783db1385041e10f8a1f0bca039419192cf140e128c08384db141e4b1c3668a1c820f087c50f85e51f221b344ea91891439039641284df0cf60b5c10f8a1f01ca278c1ef8a0f065e04f426f8a1d063227f408389c31e2e0e942654107a17e47a40da40e589be1aa410f8a1f104a14ac50e86cd14361bdc25881070696082c14186dd01ca1a5424f81eb0c16183c3718019003a08a495b85b5097e052a295c4df104a19ec16b41b5a29a1adc0da44df93aa087c50f84df143617943668a1d066a14ac26d84dd141e4b1c503452b8d8627cc32d89fd043e287c4ea866d201640045074529899e283a26fc9d5043e287c41284b1066a137a258c1a7034a12c41a784a90a0a187a26fc9d5043e287c412834b05020a0c4d886dd093e1434072869509aa28642b190ba899713344f944b1834e06941a78694893f44ec34a440393fa0a443998a1d043e287c33688250ca2127c26a8493141e487c6848a07088243546128403138627cc265813b0749127e10f8a1f0cda127c3f682fb1361127e328829120a5124e26d847b8632050486b43df93fa0cbc09f84db088a430c3a9878d0dae275481c87f304da02a416783191386286450e865f0526145c34286a31f6e192c06e81f5048906d614981b4873b0f7c45c847b1ba628dc45c847b07be2ac43618aa51f262b2c8078ac50b9e2b5409f839c88f7403c2de41d3a1be074a1cec5e70b86144480788b907be2b141ce821722022722233c5eb24a90f7e7c983de885736541568ebe87bf10ac880900f11720f7c50b8b7f0cb63e643e58b6088cb29047e742d785ae0d121efc4651172440439983de88cb10ac32d825d0b423e64880900f11720a8c8c58d7503ae3db421bc44513f20ef407a813f0a8a3e2c25b442b8cb609742d08f9922021ccc151900f11722eb450f8bc116ca1a7c1de8b8323160c6c07a809317d211d453743e7837604fc18d8e3087bf280c52f8b8d06362e0c21285630aca2e2432d86770d1d0f6e2678662879708440da437f8bd21794866437587d60db21abc58d0b1212c2192c59f0b4e0f9c03e922a84ef145432e864a84d709ac3f5874c840b081413b42fb865a446a17ac345041e4ac2172c14115b90b5e32d8fa50d220c941a3426d82821fcc3a182f90c5609b2167c5e925b909b62ac82fb0c524ba211fc7690cb203d4844846283cf1bc413641e58b9e1852089c1e50ade1e92003d10b09be08340f3838b0d0a17dc90e86b10916124c0898131078e001c21041c39d8e106a078c69f2579012619d87b6804f009c01491dc807b01ec0a4402b86fe03c4015852b06fe03c401e802b12f606dc4a88049125e1254016802910ba00d43b587de80cb137408483cb08d5014e064828480930dfc078802b007a25ec34a81b712a219742b186910cf622c42f4846b0fe240dc22d885c805700f4015804906fe014c10f89810cba0194466895680cb16ec32e87b3116e070c33885131266110c03241c38512218c443833103be1b8441a823f06ea1eba032c6510d3600b401486e50ed23f2423240538092014c10f898080a7087c2b1837f10c624cc32885e30d36144c0db89570cde110c032876f0ed2421c81b829d0dca17d414381db00a50196328835680a716ec11f845b106a22dc29d80d510fa221c47183232209013606e90bc8093087c4c0843d133d00ae1bf803d005601240db843d0d9a13744a4404b894619e4348404986fe00f4015865d0bd219a421e804900961b34328802d0a3600a4482879712c61a9c271804d0eda0d5c01a8949092a19e486a8047241648646d2404d8fc21fbc3608323066a22a433d9183095e21fa025c651087a0dfc2f486690d36144c2eb86cd0096258c22286ed0ed21e0c7a586e521861b04143813b05ea0c8c18388d6809710b4612905b1d8e012a024c37f007a0124015404b885a138c266924722ba0c12024c43d0d9a24aa015c9230a2619a42f4804b0056228434d802d005219440268f910fde1db402486ed06ee256c0238bed127901360168029092a128c49e844308ca1da47a587670dca1b04167847a80571a6c01680290cf6248c328802b092a128c49e844308ca1da47a587670dca1b0423d8287064645b2015c9230ca2443443b804d12b6138c015404d8ca21e5c37686cd11f21db44ba85510fc242e440f402b8cf61a4431b910d10ee) (ReplayFast.packedGroup 6 0x7ac06289c1138a14441de828f13720b944e4833d0d5d0b9639981d32202271429e85e505ca26f433386792016135c4df433d8d3e0cf44d689b7043a179c1488fe721ed0b960e991011f26031432d89bd09b609aa147c73303a644040f589c5138205441d5853d0cb609742d08f93073a442418585e50c7e0f6c4de41eb82a20eac0e9853d0cb609742d085991f261ccc0f58abd15822aa4147839d2212456418585e514fe18fc518846504e6085c1c18abf06f6158c5ee87951e964b3c8df8ab2851f074c0f58aa91f262af40a8865b051e46243d984950ac6103c22184a315650a3e14781d303d62a3410c81511f262af455483650caa14441d5865b1f3229fc0498315027a11a44178e5108b20ebc72a428f83a607ac399853d0cb609742cc8f9922022b14357833d051d07ae0a883ab03a614f432d825d0b6e16847c987330d3e0ef40f5839d22120c2c31f82e50bca0f6c5558a7d06d228ba1edc65b09b609ac805866d15010b965568a83146619b493741eb82a2074c29e8733220207ac5568a9304324a8c36f41eb82a2074c29e8f93220207ac10c82e5155614ac36f42e584320ef40e9865b04ba16647c991010a220b940a08315001e3f6c2f286b085cb086429e83630e820b920f5c3bd03a6196c2ad8f93151e2a2c222865506ca07ac47e80510eba125492043698a22085c26d8f4882a30f7c1b491890756074c32d825d0b6e16847c98f990e6644041ed8a9f13762a8454c8a7b0a22111432a815115120e7418582870c1d054634f82190522054410f8aa487b71a8c32d87331f2609742cd81d306d21494880852707be46241d5853d0b423e642a880c513da273432b844505120f6c30a89dd062247c411f4615873a183e09f878a87b718fc33b830b07b62772292d20b020219dc29245518636152c5a480f5027e35322a5c31b037635ac71891bd02a6447c73a452783b21a521efc3690756074c29e865b04ba16847c98f9922022a745ae89f107be2c3c5a39159231649ca1b4c3ab03a63e4c32d8f990ab61ccc8808369153a2d745af89f109fe2d1c89480f50aa235ac6c781d90c02365a1b4c13f03a6196c12e85991f263e642ad91010a4e0e742798fd1154a2d944fc8b1500be03d41b4452783a614f432d855b1f321ccc8808501094613cc25581010c2a149c26b8e2f1cb205846ab452793de2d1418d80f51a990eae0e9853d0cb609742db85990ab63e4c7cc8733220204ec7dd83ab092a0ebc90285270a02128c2798fd10a96183c54e8615954218ac54d460f8c1e270455e8aa906ca024c63f8ca48c1f18543078ab50c562b1a30acaad0c562a9a307c6551ef244fa2a5c39d158a017c4e48acb154a44fc2a58b188a4f198c30f865b04ba166430784d51fa2156c1d592051f263e641d791011f7604ec0e985b70a02128c29386150d7244fc07a854b25c91ae65b786b1873a017a30ac0c50636024c62780f516e2135c5c145278a4e073618d8093039a1852331c61f0cb609742cc860f09aa3f441d5920522023e647c98663168e2d747b689f08cc7136c5a88b651eda27e2307c65b0ab60eac90291011f323eec30f850109e6183a316c5e50cd6402a315c5e50a8d187e0e98f93220247ea0e2c28b0389185e1488558899718b426545278a4e031230acaa916f21e9c5a34527938227c44fd852706ca3a1a307c5bd0c16323c1578c588c1705940b18d648beb10d421880708bab167c2cc803f008a10822e7c6550cb22b2a29fd1b70a7e08cc11c8ca08a7f1b1c64745278aa227ec1b2853e851f2a344e08a9d14fe28c41478ac087571ccc32d855b2202149c1d584f700d20d321d5c65b04ba16642cf86950a4e0eac1da84168a4f1ccc7c986950cb61a4433b867904ba167c2cc855b1f3e0d3427b8e1d0a062fc214bc6550a4d074e32d825d0b363e4c2ad873322021a8c2e582971f6e074c8718695259a08442bf801d0c2d0a5e31f8297259a3e920e9c5cb03ea007428081d28b973e5415d8061219516f66558d9502be3a322afc6770afd14f660d865b04ba16642cf855b0a7a0334280850309ee069434a82130c92105a2abcf1f1b2a1174795455193e20c6c54e454b86ca1e243c3875f0eda44540b285448a7f03d462981631abd14f619183468a77031418d8ac68a570c54062406980d201bc1424529827e278226fc4df0c0e180c73444df9c7e180472344cb9d7608d4653400f862a003a02fcab11406017c58e449f866a0cdc515443f86620cac19b8ae08807294419a8a3887bf14fc3c743db8a221a844dd89cd13ea27b44f8828b0cae19c42228f8901510bde32b828b0b862f741b28795230a0a742ca82f685af37040bb8cf2845b3a54700816f1cb9003e10c85cb001d07ae7cc84cf15123ee454641e98dca1c948ce41c5951a0a2456c41b595c20a2454b419d866e28b2083c0f50aad039618c8bf2818b087c50f80e5018a278c083813b033a283c19c89b113aa136c336911d0fda401c86189fc833b03144f18107036a2874072821f143e1b3450d8339033a281c24781e91e65067606289e3020e06d450e813b01ca0c8c10f8a1f0cd6137419c89b113aa447408487f30e0a06740518f3303d506d60e289c3045a06d20e2c0e5018a278c083830305460ce411689d5141e27f44bf84cf2316138407a8a07092204246a04107820e)) (q (ReplayFast.packedGroup 6 0x1d166c98d89055235ba395ccc91886056467841af803206bc5ec43099efe0a9c18441c3877e453c0e184008e3f31b462e818719091c7609e813f1659036e06d833e8ac31acc2b0863f211d1c662228558801b057c006448190ae334c0bd84808e0b46048bb92b48ddf347c0bb8df88ddb1bb429445258a4a379a376c46502be1162372c6010c0e3bca370c29f00451b7e25d85fe8d7b1af474845bf8ca216fa363c15902b632a2315cd111c76060c6f1461f9bf2347c0c18e528473386c11c8e208c1b34546f481831c8514ee315861f1d1500ce06480328a57181c29d44658a56180c23245258c06383a22cc5250c0611621f3c60d07cd164e3fb859302e205bc66c460d8c0e180477d43e79dee180c79e428d9d8618346d441eb87ce07ac14687b08ae715cc03845299d3a14a2026c2db00991b166e7818f1a011af6656815f1b311ae67728e1c8017168400546b18dde1aba315c62b1952055472b462b82ae18aa357c59b0b560fda308c6111d1d198e0ad8e2c8b2f0d9c7db43e387c610721f3c1eb1b7d0f762cb8e9a87b70f9c1ed83dd2496351232dc311063e2b7a32ac213039918ae0b18c768c3f320c0ae8e2c890331a40af8d40861f2f4460b424d89020c3a123c247049a16d2039c073013518567528f2f02c236ca308ce7b0c0a3a22307c59f214d16662cc92648bff183c2ff8d628c1f37340b1816118ad17fe67a8c8285a314442898bbc849f37bc77f82d11d99048612781208aa315446ac8d5b055235722ecc5ff0bb2363c1568eba8c1b0ab478645ff8bb20aac1548d6c80eb01d476045d99d66361c1578f02875f0b2c1688ece87570ebc1d545b78b42413a2cbce7f0c0a3a922c9ccef02ee36f22aec17f19990eae2ae83ab19ca063c6da456982de05e40bd8e5c8ab7010c10580708aa315a415582ad1ce9152e01b8ce08a87112c2c9453d8a7a38f40c78db68a7b06240c18de4896b14f425a41cd807e073229ec53d02e205bc65d453d9a72060c65f43af87560ebc0be8179199907260e482ba8a7718046f6452f841e0aea295cca30c02327a294ce7d0c023a02292cd830c0235fa28ac2cd23dd11d6101812508e912d665e8d4502ee34da23ad00d04e911a60bf81771a8511963038cb488b3181c6d64437990a38bc0ae8e8c837f07fc0df40658cd60192207c2a10b2d0f9e1ed81630fa90f7e67b8e21030637121eec15b02ba31221edcc7d0a5d0ebe6dd8e2302ee33b21d5c3ab031205cc0c28cce875715740b8816f19ad0b961cc82e502de05d4671439987320b94306439999ca36d40c88e2e8707128c838437b8cb2444a1b4c44b09b212ca1aec5150bb216d219ec5b30b5213947aa430f8b56168c20d42ffa2be4682172c1710c210a3e035928884db26f41398a2e84d712542b1840e84bb1f447af92ce847f03d40dd8d6e83d7040c3d8816f02ee33c20ecce4f1aae0ab471941d785160a4454341d3880e102c2a1400f8a26178c00741cd818601c20e2c1851ba106e665c8e6f02b236c20a8c3bf0bee106a091c4450ea502a61bb8f3880a3010c106807080970a245fa40278cb6156c267804b004e07ac0a883ab03a614f432d825d0b42166c7c98f990e66440435180a90cf2233490581d900a22de45d4831b0126073407a912d093a181c6c740a98cb6012c01381eb02a2074c29e825d0b423e4c7cc8733220202a45c88b7917520c6c04984430cb203d40918b270d420a2c3e3873f053a45ec11f8677174d048e8c58a6504e644b2054c65b0096009c0f581510756074c29e825d0b423e4c7cc910100a30d743e58b1722b2462c0eb854a8097009c0f581510756074c29e865b04ba16842cd8f931f32156c39991010d46031432b804b13f60d9407a80510c7e199c33a86790cf619dc1858a17140a284451081c50d3a474c36040519ed6482c02884f71b4901467b5920b1b1a353c0ab8d5e8097009c880865b04ba166426a8fd1142e13740258a04804f009c1ce84db22021ccc013839d075602a409180510cb609742d0830b0c7e44240a883bd04d6273c09f90431f21048e2f285ed136502a602883ab004e44040e98f9322b2075c1f381ea80a3009c1d5865b22120e740f5815103a6156c7c987332202031402884db073a17941de869f0636024c09f8c03096a11d436b90c11475014629d813f05864a9a013c1510756074c7c98733015201440138b3314920ef434f82ff012604fc6018474804f01440548151077a07ac1d5853d0cb609742db8f930e660a2c18782190f8e1d043a1875f210e1bfc04981411e523d741cc8fe907ba300c0138d2f02d6048c0dc80bd0bfe25e48264051815207ac0a8853d06ba05441de80a903d605441d581d30e66440402887cb16350146049831b0376196c12e85b700a2441c3ce879f0ec21c641ee86070475014632d825d0b323e4c7cc856300a2159489483c50a9619dc35b837a815314f40f58151077a02a414784db02820c447e5826c851f02a4880873313ce17940a883bd09b60a3c4e58f910fda401c29484b4851f44047c980c50cb619ec14740a9a2023e4c06281510cb609742cc80a913d619d47e884d5051f09ac4ef40a983d644047c980c50152196c7cc8437140502a60a883bd03d6196c12e85991fa2135429e86bd0f1a40e405441eb82a2074c32d825d0b6e16647c987332202) (ReplayFast.packedGroup 6 0xc3a436c02709a5093628d83590cfa13cc27c86af241e0932435c8510c7618cc4ce48698c7618cc433c4fb0d212196009805701f515be917856f0c91218e3b592ac857317cc20682b90c35217e8ad841a90bb3f7c052485b8a360d647dd90af0d5d20a64148ffe90b3033414248578b3209443078ff303a921565f58bd3182205945f3485197b6305a426cdfb031e348236fc6df07b520de41b8cf6909736e40bb8cea833b28940ce87a2908f04bc423432d841a4b220cec32d0f4a0c7c0ce4797a49e0efc76387968c07180c7d44849827e04f45954847822e046400e80e3231d21160d68fce8dcb1b9479386031dd520ee6ce815f1d29094e129883a859319e425190fa849f0b241278df7059a3b42408c1ed0c921a52330c8110cc109a62f682688a33168483a42cb8be60dcc30d42c9849e0b2c1648dd882af14640b1815718b5146662e815d1b690ebe1d785191be521066d88165197120f633c810e84a720f40b08e1e82431aa40908252889f04ac0928d908243474409043c38b560f0a1c3c77b070e107a200c48d008a113a03cc401222e01e48a24831995220c472b483f9e0a36240ad8e4c905b43fc6fd4811902231540aa8d529023057c0a98c7487c73fb41f147a7902220b43d344a78ae6443a252c4a7094a01c22b9c5710ae500ee01d80371a1920f66a581571ab506be7298d8f02b2329a0d6c1ad035d074610881d0907739246c281531d0520de661815319d5043e08080ff2252043a0fbc0af03ed20d672c8d9502b232aa1fac0c9182a0fd2418c1591b2520666bd8c9b02b238ea121c1bb0b8a090a3d3c3190f4d1e8e3d1831f063228b23ddc7bb103120464168811152920b618d8311063e27a240dc81b06420c7c4e446558caa1072414cc7b02ae058c6384827a17227fa337c66f0ce62c0a412d1392305208e3398c46904319cc29c47bb863e0c844df46538fca194c83585830f7507a632c831b03d1207e068869490372b5c18d8a2890332ae418d8a0a8ef303d43bc41e98a2206ec0f448158cd6135c80546bd8d7a180465848138dd61fca408c311062a271a406c7110699202e33d910d00c2440a250c65f21c612841a684ab0e21202618882fa8fa711bc2368e068ecf493c76387668b63177c09083fa8b2319cc12d45398ca60c7c44e825b0fb616448ea43f78fde1fb492985b087cb0a3c1a542e98a7215fc32483b5083d028633b909680ff028404c82e907ea0f942e8807f07ed0136354804c8e1f1c3c60b42fb865a0bec3e9460b863216ec328889c8b7b073c8f3442b88563c1a294c5bd0c1632140b08c58853f137c294815508c908a6114829f0361201e7228ca102b23602401c65f1f6e200631f868e8b4f18d431e868e8b3f3c6c3008f1487871a9c2cf85a7078644da116ce21030e37120e2c1c504591ffe237846d1b951ff63f58e23032636d23fdc27f25191df60c28d251bfe060c72d41858efa33c40c28ce080bb042c02e85968ff31fe43fb818519c51fa63f48e6c8ff306243fb47e99b5e056c79541c58fd207123fbcd271cba060c70047f5a05e107a3f9c67b0d2218dc173417d912e042448d417382fa05cc975417d9cba05f467947e98fd215a46e081811b751fae0c3818d1b8d1fa60b9816f1c011f7e0b8816f19a91f762348cca8fb317fc8ae852a8fab089c96c47cf9a4e38040bb8e948f9b0a647db46c587da0d320bcc1790d8a3a4a3e2c67b0f6d127634a86910cba45fa069c0d302a102ee33d80ba85d3032c24e82a705d107160e28e2e8f871f0c3e247b58f6a0d323e3c0cb22791f1685980a48f870cd40524663a552276229ec6630a791ede32f917c8f6b0e0434a47b38ca2193c3298aaa8f6302c486547ada0aa1a523d5ce9f1c2205dc69847a9865e0cd456f47a7864226e23d2c32f066e293a3d1d299149d1e7e6e78e9908e23a7a3ccc29321d619ec93c45d38ba6405a3cbc5f3085e2ca23c8c7911aca32140ac8e2e8cc70cbc3314793996636ac0ac8e6684bf1e4c12f826319cd1e4e67682611c691e463c88d5702aa31623c8c15f02a631e23c7ce15244639ba3bec189031e36fa0bcc77d02f205dc692477d9bfe05f4670477b807e011420f4779888a49a23b9cd3502e239ba3b7c28b081d1dae2cf85a70c351d8614585b0818b2b345f980c485f73d7c17d475d8b8211823acc45b14a10d7e00c9282806b0d7c01a47198516059c37d8701053a1f9c87a4663866e29322d7cb2b06522be22aecb3f065a29d229ecb41065629da1c3c387004514ae66987591c2a05dc69a4525888a41ba1ccc18b19f10b9629e876085af0b941cc82d702f61572006c1530019103e0a18718875b14ac29243958eba3074600818d18250cfe070833e86df0e546e14007800e0dba172c13b05c9075e14d840e837f04940df41b583ae06d2126c24d0cc50dd61d68374864b16bc19247678be64382023c4a3008d159e31e8566874719e41d141f7807607da102c0bd04090bb60ff82ec846b35c411a8c588ec3344c668818519d11d763ae81750302301a3aecc2f02e6303a201c337065e100a3acc17b02fe33823abc17502fe33c2331c5ab0b46107228cc2cb0592377a28bc5190a2e16ac2d192da80f3483c97c80788387070c3318d6302ae3552331c1c302c2198a0e1cd931d16054c72b415182a2070a3a6c3f90bfd))) (q (q (ReplayFast.packedGroup 6 0x282062c45b01aa2bc2050c0330b3602842e886430e7617cc8d483f50f2d02862cd84cd0a1a135405080c5024607745dc8b95176a2b0c59685e50241077609181dd0f4a07bc2f685e514e907be09f854716ea2c8c55c828b0622103a0eeca25171e2b5c5a1828b081e0cac53c4123a1c6443434a856302462ee45da85e50c8d048e0ee81230bca17a45e24123827e1ea42a38b751646048c57a41dd974a2c245a18bc905220424193873114f10316266850d09aa07740f780c505860a1c5dc8b7d172a2b0c57d85e508861964144846b0f021fbc5d888231eae2eaa143c2870bca0ec45ba8af515721114336828907ef0fdc7c843b18bca04fc2d18546850f07745d28b8f16122b5c2148289027e19642598787104645ec5e18f57179103161d885b08143166c266850d050e03141ac83b103de028429286cd0585149626a85250b760b0a292c5390a4907be33d90d903dd14e6225813f09661e1c3c686d70eda1c1c3f2906b150e28dc5588109066219445f6819702c222721d8d0e321961a541a68f950762084c86e428789aa0a1c29c854f176e2b045c98b2b02420cbc2c7858105a5153e2dd86cd16fe2cbc2308a6a8a73438c88685390d9a16bc3578af88a732dfc5cb8afd165e0f36193927e850f135414383cd1f5214e42a7867b0d22193432e85bf16e62c8455b832f0edd16fe09f8fd31f3617043c28b328a9f3ea485180a50cda42a43a985bf163514e65a0813f1f360a9453b43cda1c6443486587c3014a199c3578b8d0ad62d02143c4d50b760a1c1e6867b0d22193429c86cd144a04fc5928abb16ee3e6c5738595006114e62dd844b0d9a289483c43cd879a1b34512813f15ee19bc59243cd8b76112c366813f09661b5c3f2906b0fb90a1e26a90e3221a1a542b183cd0d9a2bdc26a83cd050e420c5bb43cd88961b3409f828709662b8457886d70fca182a143c13f09661e2436b90370fca0a1c18c860b1ece185a143c759078903162cd84cd0a1a16c4143865d03de0314050c0a105850316266850d03de16c406282c283df035437b83390d2a0d2c209904106a6153c97940c5806616ec28684d50d9a03145bb8af70a7249742fb90111419031628684d50d9a16ec22580c5150e04fc7ec906a818b143426a86cd0b76112c1e6867f03de206c83b80c483df1aa411385df1f5e07ba33fcab1027e1ac2143c245050d02862dd80a0850f166c266850d058600cc61b85b10b760a1c050c6cd16fe2b145cb8afd210641ac14485910fc248e42888bb301422eb2292cb770a4a2aea2d8c3bf0f62438c1a68695042616c470e83ed01b648bc42f45b1852a4314185828f00d21d1c005453996ee2e7c55d8445027e19c429c4287806616ec61b86a90a1a0efc26a86cd050e2ddc57b8445027e49742598a0d0f121b5c11385df206e1f945318faf20d616c2143c6cd0a1a13548998287079b1e247fe428780661b342dd8c370a1a0efc26a90a103de2bc4581813f24ba0da44ed87870dae089c2ef92390fca0fec143906b06162a1c06d87b083df40dc36691330b7614341df84d503de3ff436b87e520d60f348f487b10d2a28dc8778ad0879b16ec83586cd0d520f34566867f0b6300cc34a856308b60d345688a230b9616c4125915a8cff00cc3548a37136a1ec42e585b1218a036c8ad43cd9712297c08481df0ff2116a15cc0330be616842d982b88043006c01083cd0cfd10fe21f898a85730ae420d463b8c761f3a3fcc6011bb91fae5db84d917451b2607086c92332045a3eec1b5152e2b14543832720cd027e14a9181013e14a23e7cba509b22ee235fc13f0d7d1d3614982e68e1f2d9458a8b510eba2962386c4b508ba164a35fce251c520f5c63646b188962082357c6af175e2cac1678f5f05bd1abe8648b21078a04fc33ec5e90a8d19be7cd82de8c8f2bec5ca8bb114d23fec23546458fba452a31dc4db254118ce07f91db08aa23422d5c5ab19fe05fc0bd8cde8b572c1c75044038d76100a2d1c335066e28fa2b4c51b0f210e9626e804f156e2e845b98b57065e0e92116c22d02ea05ec6dc4475838a11d43fe85691b7505566e08c6b02aa37421ccc7cf22ba168a0c0c1810ff905ce1cc8173031a06040ca8ce482e70e640b98e2f0312340a1ccc5ab0c660e64711463382ea05fc67645ab82e63a5228dd20f0a360b5a2d1c83b195d166e26984e30a19162e2e3889d0fb60a742c582a50fa228da2c5cb370e1a2c7228dc11923ae046a03cc42d00f1145e09d87f888eb05d43f544538cd619ba1abc29508a50c3e155847484bb162c1ab424d8e9a070a090c32f04b9032e36687a480e708449584033849a01cc33e920523d200cc2808c3917ee061c60540338c8e18cc322824d0c7601cc33e9205247e00cc28d83590b56166c18784ff07f621b2039c033049a01cc428867d0946141428b4073806619f428088548067146c1ac85ab0cfa12ac01980fb002e21a406580c70a0a01ca065c8690cfa12ac019824d240a219425481210d62032c40686be824347a490782d6806721a433e86af0e1e16ac322824d098612a4255863b0c66142c3e3879b087600cc347814d10b6168c2d586470b360f2c09046af8b560934434867d0946146c1ac80c70a0a1abc039920f002e2f8461c90ad17bd21a633e84a3049a13fc28b424d90d2093433e84f310d6) (ReplayFast.packedGroup 6 0x12ac25184f302be0ce405d80d50dee0d2c84c835302e5057e1d380d10946096c0af8b1b16e606060c08a5a84b72cac5c98a6703030c6433584dd1ea5057e1d380d1095212ac0aa867b094613cc24a86a7099a01840c0815f0b62426431a88d083032c845ab8a610b8e11820afc3ef0a7a057c58987bd053d057e22186a70b8e07140af84bd0b962a4c2308a3282bf137416b920f0f21055606884a31fd6055404f8181095612a4279815f0662087c24a825b16fe0f4c5bb425b8b76087c24a83992252420c328825b157603d47da906a84b719cc08483d3158a03d45f2825a87331aa41a685af0216083c8a081cd05ad0cc60af815501a2128c10f84ab09522bf457b84d915e2497440689da82bf1b3404f415581a2128c7f584cd013e087c0c084ab095213fc27986ab02be1b345bb8af102aa297a0afc0d109e606041f284a90956133404f84a3043e13fc366815f16b6298c55d91830fc6421c942880d1419057e24a821f07ca0fcc7f5844307ca1254355839902ab0f948948109066205540af439994b2071451b415f8732371c69e817f02be335c9078c6082ab0f9489486a902aa0b5c1e3836f075a1c4440d43f395d62bdc543844303890f9639683cba40a042a0e2c65124c6460a0aac6a9241e0f6c1f683c70389027e04f83a701a213cc0c090e709460554052437f888613bc03287750b1a408a0aac49506fe05545bd83d316e50dfe5d183d3176d0556336815517262984851824924da07ba0aac49508860f4c1e58a66813f0e9c06884f30302439c17984ab0952128c266804f014a3fac1bf809f16e604240aa8dd1240a350c0b08dfc86ff0cd41988a76813f02947f5809f17462dac22186730212171c0aa8e0117f64814180825b1f6e2b5204fc651014a19b404f8a61223a1fb436992ed07c9027e05286a9092a110c1bf867700c2027c52b83cb8bda019204fc0a506fe19dc221866d0b8e0f2c2c485e10bda4234536825b013e28ca1e5c44300ca02921bfc44306fe019214fc80d13ed092626d84dd1725060606884f3053e407c1f981810d9a10fa0c0c3f301a2128c7f584f3053e19dc27f83cb030248140a7814d0bee471c040915d02921af4345824887e70e9c06884f3053e407c25180a507e62d045c683cd17450fce1d380d109e60a7c80f87c309463fac25584a907960604902814d073213740278b730f7a0f964068a0887970344279901f06810a7e10f80d109e613fc251829f06823fac0c083ed22d60ea420f43498b8e17045b1429f843e0d220e2c29f240a1bb20c0c1c5030211d21e3c301097a10a21d3c0d1095612a4365834c874b03647db43338cda17b419943978bee426c8ca838b25ae11441e3438da1c60f121bcc1430ca20a2c189889d00621f6c2ca8fe48097159402543338666402a17bc81f06990bbe10e8ae685bf0a2c07a91de836b35d42ee8227224e44bc2fe8067041e3b62068c02701a1043619d856081a3028427a80d1086210d408683f321ca3e1c80f833b205e00841c681e281a3028427a80d1021a123c17787ad036904361bc80a081a30b7c08680a106f2034405086950ac619ec348865d048a133488684f50846234473b839723b61e9417b84dd0a510bde5ac8b7516462ae45cd831105ed034605087ad014213d41bc8431048a234424880d1251d0de621684d285bf02843d6810d06f22ee405084f505be123c0da82ef82221ed216fc10d06f22ee42668b6d171e2e9416f910d0cf62b5c1c286910d2a196432e856317860d945ee8f0f17d90b7e08683791772133405084f5174a2c240848673171e110c218824511a2124406883cb16862b5c83191db070a1a8419386590fa22f947c44021a2d6008213cc20304f20bba168c729205504360508433014210b408641b5891e11348ca82d111a1043608684d30142011c1d3844d09ea46540da42d18e963da20dac1b70d2a3e7c1a6410d814210b4050810d09ea091426988d1072e0914468813b0d9a06d48868633074a14a20dac431048a234409d8491014a0f2c06883350c660e941a08398821b028427a84d307921a9c21a843122421a54122856311a206d4886867b23b61a4413b864d1cee45ac512851b0bee15cc4ca810d0292020421084130e1e162c191887c836b04ec21884350d2a1a6c24880d105be0f2c8ed8a25036a04e42fa83470ae615e419184530f662eec168889d0fc21f6c82e829d08860be458e43cb8862034434a912121c60f9409c83cb0be90f968b59141239645a41a083e481a31a5406891db02720e041a6451ba2420914353867b04ee1a541c691cb0d9201443f942df96ee2e8c57b8b250c1640cc16f41558a3615a40968154806700cc44c404d8066013203fc03300fd174e019880a8b9700cc3e242478066091a2dfc0330ba516d601987b686fb00cc1be45b18066485217fc03305fd16be01985ca864b00cc19245678066159a204c0330811018601980608b3700cc8b9454f80664b1229cc03324150d46019835085b700cc16d407d806601f2124c03304911496019915e8a1b00cc8b1442980664592207c03319f9037601980dc87eb00cc2da43b18066192a1bcc0a1085a0de2068c69521c60d3438280d086f312b426942c3843a3f1a050c0a109d61432143c379249907be09f927c83bb1b345bd41238ba246a2050c50d09ce)) (q (ReplayFast.packedGroup 6 0x1042468025129e140c8128558839f01143bd80430082073c28187d31e6a11dc70841cf8086011401f80410b561ffc236846f02fe336a0c7ce670c0e391204cc13f027a231a021c04300aa0114008822c8087004402a809b007e0104021877b09fe21942404043808a00fc282841e804b011401f8025008613ec8404043808a00fc012804309ee4202048c18f1b81010e04880550086091c1f980110246026c009803f0082052c04c877d027e09c472b81850642205a0c2c045008239ac73084711b7d026600880130132091c0a58055004a0fcc091809b007e010449d896f11ee227c3be81850a4a09c427e8225048104860308fb6804b00943cd8091807e3cca012c09900aa004401f8041024202441d581230136245c138883903d6024c0be896f027e0092048c1230242024401f804107560b5c26a804300aa004404d889104e220140f5832102fa227c21e813f0c32193c4524091807e3ccc048417d808200fc16b84e100aa004400a805b09e61334432836d013612d42c98661001a11740be8da08123073c01f804103d6010c090803f00820eac191801100aa026c138824105ae135402284f5044a05a4048427181321f541a04241808a20740b48247027e20ac33e8816844b010c33684d50642089426a8043109e04fc30c843d0c9e214a112c09300860c842e3805700aa016402d911d042e1fc43f690870da6156c1208bf3027e09bc469895c824312e402b801301fa16f41ed409989d60892021c0270242010c2de87d4808720cc02a8011013200fc0908045008601040b486f709de073c4878093187e317c0c1819118de326412fc4e30f3504860138121054a20ca090c02711c204f413f802710c201140b489910bd6238418a89ab0cd226ac43088e1002600440a4825f068212e4442831105f604843a784d512aa09c44b54315838e17c434089910ff622d42b186f484bf010c01f804104bd0a96430801111c20c5410e8013029204f41528741210e156c0e7890e8ab70154008822f0132010c01f80931fd230f41308c6e8ab31b344aa4543a00e46b229bc045007e11c40bb8d288a4b011402084dd1c2a3cdc2388f40897319ec25c451b807e01043d544ef90c226440ef88b489af13ac3bd44b9808601043a64091807e011495683bb039e17cc48185130bd20b3c7d187ed108602444074467868646cc2cc860f08390e96338846681cf039c3708148872f442c809820d074a04442fa839687eb121420f43b1877e0fd21b3c65f06ce0ec21fac5df07e9121e2f692ce85731bc415c43d7852219b484e43278286112c148832707ae1ab42ac447b89ee096a23ac1c3063a17fa201c403087d08fe32c84450cda0a2411f434b85ae47a41a542e59c5e39640b081631aae31e48f4847484bf097c1724475a2ba0b5a1e3c3c7090e3faa229c0f51ae51146912869483db038457f40d9825e0364921811481af19e434880d703d910e61da8050886b05348b582488863069c0d280708843184c287424789461a54013824687ef171c1e0c7b31139091e123812309a6128c21992a4848f123c123843307063ccc09780c1069d091e25184e70749048e091864300fb17441df85f30e7601f412391c282471b0c09183c1039e12c21e0c4390141048e94d8575078210e409184a309e61d9a050c0a10a1d0fce02080430fe50bde25882f706990f9609e8df087af19cc2a143c78a4a1f2217bc28305021b7406882f70dc50e4e068850887230e4c1eb909107210e960208c2a84cf04b4881425d8cf2166a11fc25d07ed02ee0a1844509b612e204fc09f004e2d6204fc09f043e2d6a04fc09f04ce2c341d288f101aa27bc37b80bb0a6e12c45a282bf0d6e47a45a98117047e2a6a133c3a5013e14dc52a8b450eba2d4a04fc6cd16ae2b9433688f1078e027c1378283050229542198267223a135436e872284cf1b345ab8ae513de085c2f683350fe23f5413381db03be41ec5aa409f8d9a2d5c2198a550d9a2d5c30e85630d9a2d5c572833511e212c404f856d0a162d5426a90ba878f1b3494f8b56874b1b345ab4353829a0d4a08dc11b01c60e921ccc6cd14a10d4e18c81411cad0d2e1a58d65197e062c6a2434b8696332c0b88d56869705fc0ba8cbc866345741ed4305a4522cba14fc13d027e2cba12dc4f301a109268e3841f0bee0ea2116c0a7060907161168e591bfa05bc746415f84921faa08bc3a701a212a4255815509e60fbc25184ff0d56045c0af825b038a0a7c5bf8b1d16ee297c26c83191ef50a7e14f8b25165e136492e880d13d50a7e2dd860b027a1f6c3c1846114c611841b48a6a838b0e9c068815509e60fbc25484ab0d5613fc251811702be096c2dd8495099a0d1c19181c5163a2d4452f813d1f6618944069027140507162dd83ef038a110c592846114c50716353834706460fbc14f8b15038a174c54b429f8b761ef4230880d1369096e5a0853d171a29dc18c8461043a171c1ea8b6b099a2eda08bc67b0d520ce405d86f7069616c484c81170ab6197439c902b003e03248f5800b09a5057e36683a701a212a4255815509e60fbc33d84a309fe1aac0af84ad09a6096c354833901761bdc1a585b12132045c2ad865d2056007c06491eb0015096e29e825b095a2c84124847a84b7135c09f85470c8216042c68b311499057e0aa83a701a2) (ReplayFast.packedGroup 6 0x3bc3b48783016a11148378200816b16142e084b702aa2db202fc12701e2017c29180b50ed203b40778b5081db02d43ed87690eb6049c02f852301e214840d980310a3a06ac07680ef888a0dea076c563171e445404580ed0e861b5c77483a316ed03b62ee8ae7042a096205ac0f1016a0a741778a5e816b03c4076829d0f062d4457385950251017e02f8595016a1e0c0778b510253111491d40ef816a017c10e8a5f01db1e0c8f240b580be0884111858701e20a2c09386570f2a1bec39280b50a5a1bf46ea836106b624dc0a08311056a0ac407780ed040e1b3c7f186d080bf03c428e8129088a112c0248b7700be1f6c0d582c9171d04a602f80f1025202d20d5c31307ed04a694e903f15cd02d6392828b16a20c448e4405f81e20a74573403181e21474018805f016a27e40838b14816b1474018805f01e21f2c28e803100be0d942e1844501e2009c0da4031824e03c432b839d103606ac5a88915122227e45b6844501ea17140dd813f20d6497415b80310fc61f843f284d9040e1654843876d0dfe02d42318167025248f20d5c5c3035611141b287cb036b41bc51441ab926e24cc5018b8f012606ec09f91830bb61f8c0d0875f210e486c121823b042e0812093c0f1024e06ac4fc81bd040106ae09381ab0b7203c45a884ad036a2c541bc8200836b06d41138b5101ea2db4269831f2316364a093c0f103ca111409341e5835603c40f28231804e2e3a0f2c13f0cae460c18f88250fc618642208627089640dc26a8b77000e2e242f1854906ee128c33c8218835703c40d58b8d004e2e3c0de929f140506ae07881ab16d60794100c02716d907960de929f13f106f696a90b883571114078812786ca2f743ce877106f503c65528ab101e22f740de879481e32a9455880f10f121992078c5630a3a2ac42e785c306ca0ef4443888b0d321d7c6ea83d9222a080405b83a101e206ac38486db024e1da40dec7830cc903c655883650b861d7c1de83d90846144407883630bc22b540f285cd15ad049e22283650a8a049c22f41ab835608c40de423f89b608fa135c8411e5905a609f836880af009c5278a4505c2293412381230482291c08b8a43088610cc21e816900ae09ac52442e1804e293c10f839885ab051c03842b982b63a32055c62f01550866273848a83331a1c2da41558276449a024c04902a905a608b850e82270b8c17086870259012601286cd004e2d3a012c027169a2d3c0128b4b048e09045a2811702d22c2c02480e716a22b8c2f4846b0fe240dc5298b4d004a2d2c22d8563022505a60aa8b4d048e2d145a7802516960cbc26e82cf0fda1cf436a8a52804b2d340128155843e2d42012c155004a039c58541558e662d3c2b6824102aa044e2198057848218742878283050200fa012c733169e05a490c81991692193c288907b03b615b42f787fb13da086418b8241048e0d3c5a2802515c60ca415c8a52804b09042b681130d2a015c012850a857317b433584e9105e0b5481c8473111907760ee821f16fd07760ee82b9253e2dea15cc027057107760138b7d05ee077215cc6cd16f9079e1c584e709460e5c24640e781aa1bdc0738e77067249641a240e7848239da03ec4ff01a101e60f3807880170d44217807d0572002a006c00d01cd0d9e006836686e3003423d42f7801a0bda12dc00d04b50db6006839286af00342184021801a00821a7c00d074d0556006815481a3003406842d1801a0b4208bc00d022d0c5600687cc85f7003425342f1801a15ca152c00d09490a66006880c84e30034250405d801a017212fc00d0b2d090600684b0810f0034043422d801a0eca112c00d2489078e006834e839f00341ab41c7801a1cba0c2c00d0e5905f6006843a8133003414c4071801a0bc202dc00d0e450166006838080af00343894055801a0f3a022c00d0c41010e006871080830034371403f801a1b72012c00d0db1008e006868c802b00343414013801a008a008c00d00e1003e2d485b308350036021800f0026004400684f3002a05240e74015807e1aa401291e700b6015c02a80590e36177c007800d09e613e4021801510ca070c3cd84c10602416c2148371091211d41a6403f801e010c01f804104be0eaa012c00f001a13cc0218057002603ec2ff400d830a010c0078055008a004c008803f00820fcc006814b075607ac27a8098801b003c1f9800d0086011402080250976146c3cf853710ca20b2012c043007e01040be81ea801b0614007800d09ce0092006c00f007e010c02081c703d613cc27a80550022005402d84cf09a2026c1b688650cc212d4386800d12421afc47541cf90ca070a0e3c25f001d0616275800e8087003c27d84f709fa010c26b80110026052c01f80410efa01541f980110026052c0228099a242095418583408087138c0074025804a253c2ac8958801f003c3bd804500860154008822d0136026443285290a0604361228f628133004402a8045045a026c007877b00ae004c01f804102960b5c28180fb0371003e2ea877b008a00fc1f480410086123402a8013002208b404d81cf038e078c0a582d70a064bbc08683430132095c0c28025129e23c44a3893b1186003c40b41cf80220154022822d013617543bd803f0082010c2468025039e253c4ac84db12760f2443282250902133c2ac4225808a)))) (q (q (q (ReplayFast.packedGroup 6 0x98468f420b8482082a109c31105bd082e03a834c840318dc40041b5816e0e4205dc32f017506ae0a7837c833b056439541278906049a00ac01505a901362b3804c822716ec1a440df89fe002a031c0630689034e1df80d2819b0a9440840cb8d36194a05ad1cb05d10216188871880eb00641418281007e0344210869480c700641a3405f80b208b434a402f85e21a54242849a80330d0c06681a50226017c00c84fb005e42c41b88f7d2382037c03181ed00ea040403f8085150a0c844db91210f71021618f8a3f15de03d46cd8cc904ca35e203fc3af035501d61b8884d1e2d018e18382a115fe1df2017c11300be0d0c017807500c64bbc0ce407586864bbc017801909f613540d2811300be009c3d3804304fe3ea434a85630ae201d44a2865b0d9a2a1203ac7a3144a1b342f3866d0d821fc481b845b159e20241e2402f80320dc41a18f1700320dc40d281130202017c066834300c600bc42e827f08061a9427285f1029a20c4153807e80c706d4201402f80be0d0c97780ca80330694089805f019a0d0c12090e500c60d5c42c803f040a1a5489085710f72100c066803f10223ddc01781d500320d7c0538096805f033401f869500b2192442c82e922ba029c042802f082d018e1a190e50482009c0d281130202017c066827b0416084c34a85010a0a128c7bb82192162080403a80631036372436685a280eb093c05280b5106201d424f8a8684331e9c12780a50196167a10ac5a90b661072100c09d0611017e1a1824100be19ec42c92590426421443e41b59d520dc451e4113868606d487584af220649ec08941b5834a0d0c06c8219036a0fb48a082bb063a042c7db863f0d66100c031c0b500c605946578c41032231820dac65f0686080435191a70aa6216429781b505e908061208221068642d410c80d9034a033410080fb002e029c10a80968447197c353850d062908861a192ee84330d0c1b88219044203643be422186e2056210cc1a52282042c271814c842b2174065c0cb087d074e14f81d30e39081e25482058aee1a5203ad2c3040a470403a4205a5860d7c03ac5330bb2180403a42018f62200c957803e83fb179c2f18a7283cb05646068be303ca05c460c41e597c607940c58c3a83cb18e4318886683a71b344244159a2ba056429d41bd89f6141496d415982b2023e060808f22ad06d631f850c83573b6c1d78dff059a3c2a0b6c4a30d2d05ae35384c50c7a1432028c3b700a103f60608133216a023c07e415982b220c4363815d18ad05666aa8c7702ca20c20aac261236633820a0c1f903520aa40fe870b05d5049e33b83a8820f437c95840f1a2920dd2077d15701a102d678c8df703223472055cd3d02b23182050c1591881025e3fb808b8116062c0c38cd6811733b40c88dba801b051c006405f84fa09ec01f805f01a209147b1827f0cf609f413d803f0d22197434a805f008201648e580d10a12074c073827d04f600fc02f8041029a0344284840d068e0b640f5405f84fa09ec01f86950cf61a4412281a506860bc432480ab0432211a020c03f01a20102025c18506e2008a018c68f0d22084425583570531002e28180d080130024018851d0c86002a024d12923c20282005c00b0eed002602484450a3a173c018869f00be025c00485df004e022c5a18bcb14f21aa411380d51612012c7d78bc8811712b402480310012025c02f851d0b9e170405a8227231635d4610808b0b820c7c44e87e50dfe03d40b68d9301c3067c08b40b5895a009c14f89a501ea41ac3ed87e50f061bfc8618167085a0c140cf838280130384013809700be0124222851d0b9e1a7c40d80ef16862f2c53c80e7001210945848715016a17e2077c0f5037a42e42b187e10eda1142070c09700be147402485cf0062289c4f585b90d8628a483580e101ce276a076c02710350386222869f0fc2208c68c8a0d214a288a062c42d050d02d63a88823220e49245d2409780be2a5c3548ad50092111428e8031095a28dc09f802715ae02d44e4822701aa35d45438c21012e457406289c90bbe12cc3c490370fae3ebc56840c589aa136455d842d0cf2128c1c3840101c2449205ad25d159a13643f18abb206e42940738ad10fae2a1a059c02715ad017e01380b52572012417984ad029a050c28e85cf0062395c1b88e5909b2017c56a8ad71576272497690a5094620f43f18ad11caa353434c845d0165017e0838a2700be28a205ac049004e02d456a8bcb0b820de205ac04905e6009c51280310bbe050c222851d0b9e02d456b83850516031437d876902d6059c231808b033e12540689160818b1e0c14e91ed025102d62dc837908c228da02fc5b906f101261188049163a2ac42e08a5f043a0cac1694049956200c40248027171e280c2e0906b027e06f43ed85630f060da45bb910b1712159494d8b8c8093009c5c785c10d522ac401885df044e41ac3f1903706a23ebc52f8b8d17121594062403180be00c4093856300922e342f987fa8093017c07881270092158c2b28b89016a1f6c3c18a9122162dda05ac02723062e3a02fc05f06ca03c405a87870eda03ba05ac66500bf111402f8031024e158c0788b150d52089c05a851f027e050425b836907762d6c2df910b01d9050636b87e520d60e745b640ed96ce15945b540b580be2c54222803101e2) (ReplayFast.packedGroup 6 0x84417f811f1df237a40c381911c86020468a411f8c0e382c7618edd1e1a0a3408f82cd0352078413982ec81ff011427d85010a0a3d940a6815907ea059a056d237010202b412440458946140400c80ff009204dc28284fb034e0bcc978810b00c60ce47bb84a906ae067c0ca804500ee04ec817837504d603ac121819102910dd607683290692179407484dd01ee084429f806e80ef20c40dc80ed09ba0d22022c6a909f6141403b922122ba0a9c8ac801b002e01120f2c1e500dd0dce03a81a50ade187207fc4fb01fd0da626a88d106c50d9e1ab836c837b1a54293820503790d962fb82c8850b0f7c3ef884a83ef01d414241678f1e07dc0b342f985f238b4680818b1d450be63ab877284c7110c33584dd04c500c633d865f21d64434254803084cf0a4c33d826705cd07e633b82f10d1d00e60fc803885772cac1458ac085071a5434883b51e85079604982ba83930724968413385060be2024c50109f61414099914122ae007c0f281590092049c20f4045883e0dcc02283a8839f0b9414882f482f30a5480d81ce804f009c0bc41fd804e07f20e9c02703a50d8e013863a86c3009c3d1435b804e28921a5c0270f4d0d2601387ba868f009c3314345804e15721a1c0271d6d0cae0138fa88653009c6e44327804e3f3218ec027132d0c5e0138a688623009c51a430f804e2c8a186c02716590c260138bb0860f009c5694305804e297217cc02717490bde0138ba085eb009c58242ef804e2efa175c02714e90ba60138bca85cb009c59f42e3804e2ed2170c02717890b6e013899a85b3009c54242d5804e2ae2169c02715850b260138ace858b009c5b442bb804e2ba215cc02715450ade0138a14856b009c5d542b1804e2b22157c02717350aa60138b34854b009c577429f804e2e0214cc027171509960138b86848f009c5ba417b804e2aba0bac027140105be38f816f02ea05ea0b7cc6b02de31e2028c13700a1031e0638744840f053c0f241eb82b207aa024c0270092455c32f80dc80df009c4ec829913b601bc36689d68247081c132406f8532276c4d785ed00de274c19b8123048e27344e88815139d01be013806f13b10a6697889cb0416275c01389d90b76273c23089ae850f34840c88dfa8507009c0848b08807300e408f851484ff04c413f41ab898e130c22a81aa80274adc009830c85030a2c19782f88017186c8a9800a84ff3fac33d85b084eb10640f7422d89ba136c11642658af20d5a131c6592089097e2168c25099a480c2718081086a141a12cc409019d092e09f8fef06d108ae1b6801900e10896273836c80a7092c029420d89b20c9a100c4e1030a138404b848e819f123c270844d2556025e0f68f8f06d900461da80cf0021024628b8097012233ca0fbc187031633820f1cd1b030637d2096c12d2206046a0ccc47f03310756191806282f705ec62d41cb827a0b7a09ac4a306d901be271813480cf01bc03381c180e600420bbcd4102ee33220dec2110021004e1158012832b078c30e402185b600841b34005984a138c1e484cd0bae3d1c21683fd22ba00120c9c3fb0a060ffa0bec8070c0e1e4a004cbb700122f02045c08b032606540c68ccc82cf33c40c88dbe82cb0c7c0b341499a22181c68f40e988b211940b286e4810305340408f6301d20522063c4491d6a0abc782407180c601c411380ff2246031c9038695042249dc0be869504220c043798fb71aea07542bb835682fb06940be84cd0a0d03fe03880c7044e03fc1859277240e140401f86b9039647ac97c41539c2a3b7c1668f1081ff18fc31b807109521414018915d07c501c603882512326054c16280ff044e183c2cc84a3095612a41a68357034e084417d8201061638740de407182a603fc3078251030a46e40fb84c300e212a40e083570bfd07de12c80fe8393140408b40ff839203fc1a641c984a2470423c87b910ae084434941799572137456b40ff81fe089c8908467061503fe34a82510c1e089c930919304220ed42bf867701fd05566d882ab1e2103fe06f8691048a03fc2984153869a43140a3c6f3021503fe2618d7481d7013c0af40719f0601c425e8ee480ff452c2348cbb02f6191201ec2e50696054c15c402382aa008c5fc807f01fe03ac01e87b908f2373c31b863f0a7220b207fc07f003205e203fc07f01fe00640fb40ff80fe008c18081451bf6051c634831d256203fa03fc0eb039235040118dfb105a373c03f827e83ef20b46e741c9804606b6379834c82ab008c6fd915d18d2051e0b281631a821bcc6e740eb8046051c6fd834d0de6488413f8d4080ff37a467080af04ca00a46fd822f018e49dc6f981250556080c03f80eb23de07dc16388451bbd03ae1c782251c220e7c1cd8e0b07d6380a03fc5df01d637ec6f4926b039201fc0aa8ddf041a1e8494986031c2d01fe6fd8de919c202bc117830e807b37ec1178de919c202bc3798d411bfe098c14080c724ee00f42ef8df3024a0aac10182750e421cd47d682c700fe06b47e787a10d861e8a01ec6f31a8211e48b5803d002e097a140c27f1bf500f66fd803d04ff059463442658072152a12cc5010699093e068850e848737e43038de28477009c5ca422d804e18ec5cb822d0d9a057a116c4d5026b10cc12081170a1501b6035806d0abe04d2110ce430c0e399210cced51dd6)) (q (ReplayFast.packedGroup 6 0x2947c3865109ce01340db90d521520024424878a809b001c06780a51f0e06dc86a84a3001208ac26d823f24ba2712020c0070946139c1b6819f010a04ec7b98848806b019c0084007809a00d400382e30082128c7c3910d05d20c1c02982e10a2619a402c82cf0fde039c14c876105c901660208f8705d20134073834480a701340f38040809b010427380410946436c1838679006a001c171836d034e069434b810f019a3da434a813f0422076201ac00705c6010426d804c800f010418e82db000e135402782f304b2033c61284f1060e0b14174832f1ec204ec175832b05320a0410e82df25c603d43a0873f033e05fc0d080931faa1db4393836d04d20acc24a8035017101367c382e8800f010427682eb00b201047b0813b009a0ba4226800705c219a488e87ed0e7a014c17281450fe240dc05283a506ee075c580825c80b301047b0813b009a0ba4226800705c219a488e87ed0e7a014c17283370d0e102419c8307021e01646ce4053809a0ba419b804107ae0b0c17a8409060d01367c3804180c20bac02f82e90bda0bdc26e866b066e1b043f69007009a010417a8065060e0a4c15f82e5027a155488190eb04121a14029865f0d4e480c09080dd01dd019603082eb00be0ba42f682f709ba19ac19b86c10fda401c02082f510120b9403284e305a1019677e82e280c30bac02f82e90bda0bdc26e866b066e1b043f6900700820bd403082e506720afc18384dd0532476c22180f500a6138c6ce406185d6017c17482f709ba19ac02681db00820bd41798809115a053418380a3220604b427192050de60344295405f808243f417a404d80820bd402690fd05d1013617b84dd05ee19ac175804105ea013418388090dee0b9202cc0f505310136020826705e90106020821f05d1010617b8673058e137419a82eb223a1fb439e804105ca073c1f2404185ee137433982eb223a1fb480385ed00820a642218065092a0134029c1ef05c50136271810b06da1bcc0e34043866a1d5407b87030b1e3a5a020c2f7060e0a6422182eb0512137434e81090ce60b1c88e87ef20c240f441185ad08fa0bbc05482e0807f13743aa80f70e0616342a1403d822e0d8a013c075001f003c01390d5007a087c1a0812d21d6099c03f8798801f006401e828f004e0a54083805f049e01a40e6810b21aa197c026920501f619dc185801f0752003a01ec27d04f6009c10f8019006209c4020803f06820a0c02f87b1230201b2013c01900c2010c0138285038a457412d853a804f010c037806100ea087c00c854107b645741ed8253038620dc0298371022e0164013803c80b3154403e8171055a3532021c06f00c20064021849123ee0ce4122824f01020532021c3ed00320dbc12d91db00b212ac25480430499016634a813900b2093a037c01900dd01fe7ab820880fb341c0b88e3080c3018403e8227067209f413d8075003201fc89086950616020c020805f014e0804248918b0271029e6ba9295076a1014203840b1fe6434204ac0b302f60b4c31682b88107018403e822b00ff018413e827b007d01f610f8061068209f413d8075064600641378041007e108c1b692d10d2a091426a865d0ac60d6c19585e50d9a0204037807d00fd020606f8f6280ff1b3430487c10f7e3d2c36092cf0c52091c11d80bb061d01f62c185b905520ac414f8263055d0186030834a80df128c1124061810201f403a833900fe018417a8083060d018600c821f01020ce403f807500fa02b4034828f064609bc2f2806f05b20c9c188817b05a619b47c88217066634ac3f882b903b6077c7ea83bf085a0d94164811d049e0e0c887806105f6028c27980c901a501be00c821f01020ce403f807d015a0c8c1378095063601ba04ac5e5012a0adc0538316815b135409a822c814f085c3368f911a561fc40ed81df0d320c247ab867723f24b2c15a40958bca136c7c887f10d323f5411f8175060a1ebc90981db04ca3d5c33b91f925960a7a041c299047e0b8a03fc075051e0ce403e821f0032033c080811900960fb41fc86df0dd201fc15580270a51020610f80ec80fb01d410f80ed0d9a0ca2029c20f00a5018602c8654804345740e283db0007023c8ae80030d8a14ea001c08f0d8a000c047807c8007023c8ae80810106058c714915d011e058c21b802101a202dc0b1915d03ea018400f81271c4e11dc0da8e2522ea0f4421387650ec61d243739217000602541178237047220a410780c303ed020e8f4816e8103023c8f4915d02ba05ba02ec083014d008604791e922ba055c3bf902e80370174058802080270304053801b002e004c14d8afe80ab124431188d080a32ab456083070ad62a4a006c00d00a9012602280ff04820204024821f09f6140428280ad02bd012607f8501040e06a4345827f034e00fc1088051026e020402484fb0a0a3cec7888db11d8a054c05e812504f208cc79641a981020904280804501fe13ec2d381a90cea19ec0f087c306823cc20d4c5a715b60cac10f81e11e5904de0408241008a03fc27d850100323be409b85a703c219d40d441e19ec6057a0d4c01915b60cac77741378032140407f84fb1df23b8c04081a70482081c02886890d163b2c17f8de9059a02941f782e71d92057a040c1a7007e140402280ff040e012427d850500320f9c02886890d16) (ReplayFast.packedGroup 6 0x13f412291e104420574032815b18ae0f0c264403f859a00fa03ac4c500df0c94307406d82164ad46ba800f00921bcc34a90c52599001e1b980068017002c003402f805e001a034c195000d019e94b800680cb17ec0e940618416001a02fc863000d016e11e800680b30b2c00340578a32001a02ac5fb0169014e3b5800680a30904003404f9f46001a026c351000d012e02d8006808f3efc00340458bf60c9a021c57d000d01062bd8006806310cc00340238c3a001a00dc0e7019d00266f58e450306345a003c023000e3e1c01840078046006c00390fd014a08349788008807f08cc0a0402f84820d3a016c6bb0459009601692268047008c00d800709260094004c0091635009607380a5066a006c26d8009000e04fc94887db21922c6c01280070012435425184e7155a08ac413402580120cd400d8b730c82296a011c0091719006e01f802f0096001c004803f005e008c0128b73009e2ab418f82c7027612448ed801b022e17fc8ae90e8803700249788b8d033e01140d381a505821a54178801a807f00fc10d802e807f00bc0128023058e0024003803f0212138c58d8b8d00aa137402081171c290106148819f027a010a01fc025006300245b940258012077401182c7019d008e011802f014a002401280e7163500960048409155a001c270802507de2e32012c13d063e0a0481c8c250fce460c012402f80120772011c0a50012001c0738b73163643f40c08b8c803717a45c2400f80c6009c1a64009843e006c02080a5066a00c433580090046057c0038047001e01441e688491656151c1bf85e9005d003e02080a50062087c011801b009a003c0cf813f007d0136560829502164ad40078049034e06943798695011a0c2c033801104a9011e0188041014a087c00d84430012008c0af80070ca208fc1448781175e3d5c0238ba8808300c4011821f0036001c020804d15820c7c0738b2b05760cbc7c6404d800e008c020821f003600c4221800902be1944073832b049609d42c285c115261de4599849500a5010615f865f00460024003867b221a07240a680490956081c2d881ea8063087c004802302be006c0038b93008202940738b21065e01640828ab700622822020c009043e006c0118b9302be111453081ef1f0a4072011c00900462984221821f0036001c004804105e603ac011865101ce0134519804f8216012c379800e809b029400382890f0229c47ab8a6d008f14442e085908083008c02b821f0036001c328832f00820c6409e88d50fda4b3c2c785810e2e2ce2020c00900462982017c4950719008e10f801b000e0cdc011802f090e1fb439e86d4805f008c0048007005e135400284610b8e027a017c023043e006c19b8009000e19442308319027a23542e087ed17320b3c7ab8b9c804700240118b21043e03ac00d85ed005e1f6c7a58f9101ce0292017c007001219449768a09044e012c0a2802f156e462c18f80f5008e3652017c1792302042c03680fa8047138c01186a7000a087c00d8337090e1fb4369800901d617b4017804101ce2c4a002c4cd000a01e2020c007219e174c073832a805f04ec00380a50922042407b80e11c29008e10f801b066e121c3f686d32362008c0c28b1280471a9c10f8007219e012c19580630ba60d0200dc00700362edc004815f1746267c4d18023005e04fc92e8169144e1e243c686990e0e04b40208295057e11e48c080a50646009c95a8bc117760af408483d3032e37a40d98ddf092e12640d18f5b03f60a5a020cbb7000e0d4c5a0402f800e006c5db8ad500b201045a04023800e006c5db800902be2e8c1b880df022e14041a1819f027e49740b48a270f1a1b5c38087e500462b5422381648047006400383f100e22f040728b40803700245d180070d4e00bc0268295057e029408d804b203604240118371022e12f4379801a809b00bc020cad501ea001c18f80091746110c32880e7014a19cc14480cb0ee2118c24a8041144e089c115918b008f0dc46c94041800e110c14486730d3617240f485911782144c5e3402f968200bc56a8447000e04f4042819f001d00be0048ba3000e2d041e680a50d4e174a004c02f0012111426d84ad009a1a1c273813f03de1e3481c8041054603d40878d5701ce0532020c02f0012013407390d506561e145494009800e00bc0268f870ca2002414982bf16820c6402086d70252165429e83d48083001c18c87e525a622745138ff71775002609f8445000e12b40048ad5088e0c7c02c882516822dac06a85d7144e1724566906f0fca0d6437f80c4805f01343438f87000e00bc5db84e704b230940878ad5088e2dac18f91830fb61f9414e86ff1b2a001c18f836b009d00be86a804d0d0e001c07384a325a21a54195865d0ac6010461284e1008e123c24e8113021e0db41bb841302220f042ab81a7005e1f8c3ed804f1ee640dc14e813b0df20f845384041809a039c5608b2b01ea010202cc14306f20c4c14585870b0a0bf481f90aa80a71974968400f869a003c031404d819e02947c38007009a2edc19a84e700a62cac09a90d50632067c0e58ac080a7033c02680a500a6284c1138d7514ce46fc0f88baf03be43540038ac123160c7c2294053819e014c86a8ac080a7001c56687e10e4e0c8406780a5051247240dd81b7175101362228007019e))) (q (q (ReplayFast.packedGroup 6 0x37c3fa86b5045246cc36680ed006d004e271814700050046081848f003e003c00882470212039c1524011803e039c271821f000a000c93b80490022476c00f8103091e04cc00984dd034e00640d2822b068e06f41a48ef48027000c93b8049003e069c00c81a5045636041a381bd0469004600f8103091e03d4008810901ce0b62008c24701ea0b52005c4e318d631a46338c45099a11b4632921918c6117426e823080130534001c00b00a2002c008801f000647a401c40038016004400f8019034a012400e8003030e062c0048695224200d401040118016069c00e8003031a062c00b8f7f002601048f48011198a0a9c0504013802e002c00e8003031a061c8ae801301fa02aa00bd0e70016061400c81a7034a012400e8003030e0ce4012801701be008c085802900ba0a8408a8243226200ae01680ec8053002c00b80df00320ce400e8003030e062c0108aff01c608541854023802e037c0058019003a000c0c3818b23d2008c010ccdd0c0e334200bc00b034e0694010801723d2059c02e86370c7e0a5401940178016006401290e7034e0124085801702ce457402e913100ed005e0058019004a0ce400e800303162bfc00b92210339000e0058029092a000c8f4812f003200ac01d81a702160614012833921ce3ddc57f801701c6488418585a10b6600bc0de80d70a7e064c022886d02aa10aa01dc00323d2002c00f8039a2060362015c00b000604bc00c91e90056457406081b901be05f4034402b800647a400e804702b600ac0c48f188057007400191e9008e056c6914011a42200f2001c01d000637f40c18d2322ba010c00540098016069c00e8051048a448402e803a8007002c00c81a7034a02fc0148495003a000c00481e300a21a5430382f10056004470680df02cd004609581830072004421c82111a1e00fc6854039840604ac0c18d2d073e02f41dc81090a69000e00e815d0042457400e815b00063162014c01d001601240148e1303063cac699915d02ba32da014d1e9001601243f44023811e002a00ec063001600640d381a50092008c0c2801f0cbe026418a82231f2a05ac8ab863d01be0074264807500a6137c0e082052599008e014863f0016069c0108023003e0c2c2d085a90b66103c01c80df083900e60058029004618fc00f830b0b52069c01085a1081e0ce40d2862f0a9e059a017c03100ad008e014863f001606940248023006a1a52011c023001600a431f8fb70c5e00640d381a509be01cc0e081f90aee023c02a40238052002c7ca8019034e06940118053011a016a014c00b0092432c01780df0016006402480291c8200e473140298016006401780df009200a47298e3b0073181c02540298016006400f802506720cec01781a50202037c02480ed00b200a47228e390072352202cce671aa2392c01cc4db0556270419082d28053456405e839f0c0e015c011830b033607441508aff226200b46ab8dc11c6e393c0ec8029007100be00580490a0e10b400580490032069472b8e6b1c9a390c34890cb00a212747e1801f1cbe3554012845d055609b2010c00b0c7218c402486908017016401085a5072a167401386a70d4a1aa4005402186da00840b982d7005e01e400f402f8262197c017806f078d01e6010817305ae0ce409a8fea80df0b742d84021866247a4010405982b20be2027c0e7221a007a023cd9d1aae062466540418116024201ec1ed25822bfa017c65f03320f1a012c071001d007e0078049003e0534086800f00c600940d381a50032007c8d9804925860d7c0a684bb099a037c93b802f00a200de074814903a20bc401b86eb007a181c6bd8c9b1dda3b847568125073e07fc07981be807b3bac10c85d9099626b2017c2510b32013c07485311fa24b441a04025801e006400f91b3029a0d2c01284bb097e133406f92770b321072012c34b001e0064024801f06be053c017860f007a16840128694807b003c00f814d00c60d2c00c802f0c1e3d3c39b8599034e0694024835f04ae06ac19e84fd008e0d041f382f1102500be007801f029a097c93b40018c2a00041ee816102ed000600086110c0a1bba012c59904a20d748e7400b8016019409a803d181d007e007801900de00bc012801f006e062c0c88e491c7636e410180af0a8235342818029024a394c303904d073e012472a401f80de0104012801f0a06052402c402f804a007c03780190a063bc47928607005d010e0478834808301e40128501003e1a54020804306cd01e6012915d00de140c00c808f00f900ee468835500c900960ac801f0092091426281a50032012434a801f00de141c0d38011087207cc01d91e1106220fc078844f1e3a077409f8e591caa33ac71d8e5109b202bc012401f89d601bc1b880630682007c8f08830803f139c1b884fd09f645749688631034e006402882450d2a448433d92d104ee01e48d0801f003a005c9198531013616dc5ec407d835e181c40c40798c56181c30f406f80c2003c10f806e80eb01d4264406f80f20d6c02480190696091403e850300de132403286cd00c60c8c00c819f031e136c1b48f6103ba0c3410982d280fb012434a824500f20d6c0d281a700320d2c262850723c2004421c883f04221b34032825122ba0d8403e82ab1cde136c169407d9a9232f41308d4680f3069c024801906e2) (ReplayFast.packedGroup 4 0xdc427e84e7044e3ddc96692b523c2047c3064001800a00540d381a500c601240288013004e0754978806d183e139c27e837109aa1a548d992c3000202749668011006e03b41a480c70d9a025200ac1a7034a018c024869505e2004c8d980e703da009c978800500e205b470e8c1f013a4b3491792b52586005406f841e802b09ac015828680270124091869480230efc8b38150801b13f40074007a40a143a000c01f000e0c0460f86a900220004013801f06e2094442b806b042203e400685fe80030dc427387c724ee036c89e915d00f60cfc064814b08ae0004214850e8023007c00383710606307c35483b10bbe10b497c8415229e022406d833f0296009c7f68411000200360248694800f009c00f86a906060134273803106e238740338fbb035a17fc0d391b3000e017a002c00f000a007c27180030de6002e02487b0800b006c00684e300061cdc10f801701be0124009800524ee1bcc09d819f00a2069c00c810b01ce08ac3fa8011071207f412180ed069203dc0f2800a801b138c0018737002e037c02480130de6021c00a800d00a2069c00c81a50216039c11587f5002206f41d686b50361005e27180491ec618d431e854d0a0d004e02480510026138c001800524ee1bcc10f81a700320694073822b0d2a091406781bd1ec6)) (q (ReplayFast.packedGroup 2 0x1c10f8001000a019411040078de6001a005c00b001d00260048001001d000e00184fd00020022001c003001a0db2001c0df002213e400180970fb246e427c800307960022008c00f0092013a004c0050011002e000800b003d0006031800122b2009c0738049034e004c02891210d2a0174001830b065a) (ReplayFast.packedGroup 0 0x30800f0012002c00c800306e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28219 : (runProg 6 (evenMask 217) (s28219,get4 s28219 0) p28219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h92 h94 h96 h103 h106 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28219 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z5155 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,Z6236,Z1976,Z1976⟩,⟨(R u64 Z2876 64),Z7262,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4298,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),Z5321,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z6788,Z2220,Z2220⟩,⟨(R u121 Z3038 121),Z7432,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4494,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1485,Z5499,Z1485,Z1485⟩,⟨(R u112 Z2493 112),(R Z6942 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3458,(R (R Z7689 u92 92) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z715 15),Z4689,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1789,(R Z5777 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z7115,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),Z5183,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2029 103),Z6372,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2914 57),(R Z7297 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4345,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),Z5359,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2273 112),Z6826,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7480,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4560 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u14 Z1520 14),Z5555,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2573,(R (R Z6997 u46 46) u94 94),Z2573,Z2573⟩,⟨Z3547,(R (R Z7750 u46 46) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4718,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1837 4),Z5812,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z7145,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4206 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R Z5221 u87 87),Z1100,Z1100⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7338,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4386,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1338 u92 92),Z5393,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2334,Z6887,Z2334,Z2334⟩,⟨Z3237,(R Z7529 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z609 14),Z4600,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5583,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2610,(R Z7049 u46 46),Z2610,Z2610⟩,⟨Z3594,(R Z7843 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z891,Z5080,Z891,Z891⟩,⟨(R u117 Z1903 117),Z5859,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z7185,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4248 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R Z5281 u87 87),Z1135,Z1135⟩,⟨(R Z2158 u46 46),Z6755,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7379 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u92 92),Z5430,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u112 Z2428 112),(R Z6913 u46 46),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3355,(R (R Z7633 u92 92) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z664 14),Z4629,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1724,Z5686,Z1724,Z1724⟩,⟨Z2665,Z7077,Z2665,Z2665⟩,Z3677⟩,⟨⟨Z938,Z5107,Z938,Z938⟩,⟨(R Z1950 u46 46),(R Z6086 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2806,Z7224,Z2806,Z2806⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4141,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z5161,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2010 103),Z6262,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2882,Z7275,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z219 65),Z4310,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),Z5328,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6794,Z2233,Z2233⟩,⟨(R u124 Z3086 124),(R Z7447 u94 94),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u15 Z512 15),Z4499,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1497 u94 94),Z5508,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u112 Z2503 112) u128 128),Z6950,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3489,(R (R Z7695 u92 92) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z719 15),Z4694,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z1803 103),(R Z5782 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2726 53),(R (R Z7124 u46 46) u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4170,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z5192,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z6538 u94 94),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u57 Z2922 57),Z7301,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,Z4353,Z334,Z334⟩,⟨Z1299,(R Z5374 u106 106),Z1299,Z1299⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z6844 u46 46) u94 94),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7492,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4570 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,Z5561,Z1566,Z1566⟩,⟨Z2583,(R Z7018 u46 46),Z2583,Z2583⟩,⟨Z3568,(R (R Z7759 u46 46) u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z5824,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z7159 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4217 u87 87),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1108,(R Z5229 u87 87),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6733,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2944 121),(R (R Z7343 u92 92) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4397,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,Z5406,Z1346,Z1346⟩,⟨Z2346,(R Z6897 u46 46),Z2346,Z2346⟩,⟨(R Z3261 u128 128),(R Z7568 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4605,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5666 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2634,Z7056,Z2634,Z2634⟩,Z3620⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5868,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2762 53),Z7194,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4258,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R Z5290 u87 87),Z1153,Z1153⟩,⟨(R Z2162 u46 46),(R Z6760 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3010 57),Z7386,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4474 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),Z5452,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 Z2433 112),Z6920,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3375,(R Z7645 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4642,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1736,Z5703,Z1736,Z1736⟩,⟨Z2693,Z7083,Z2693,Z2693⟩,Z3707⟩,⟨⟨(R Z964 u87 87),Z5113,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1961,(R Z6129 u94 94),Z1961,Z1961⟩,⟨(R u53 Z2817 53),(R Z7234 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4149 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z5167,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2021 103),(R Z6310 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2901,(R Z7283 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u14 Z243 14),Z4324,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1248 57),Z5335,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,(R Z6808 u94 94),Z2240,Z2240⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z7455,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨Z529,Z4509,Z529,Z529⟩,⟨(R u14 Z1506 14),Z5527,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6972 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R (R Z7727 u46 46) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z723 15),Z4704,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1822 4),Z5790,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),(R Z7132 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4182,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1082,(R Z5200 u87 87),Z1082,Z1082⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6614 u46 46),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u121 Z2931 121),(R Z7310 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4361,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,(R Z5381 u106 106),Z1310,Z1310⟩,⟨(R Z2316 u46 46),Z6854,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3201,(R (R Z7512 u92 92) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u68 Z581 68),(R Z4582 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1570 15),Z5572,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2599,(R Z7027 u46 46),Z2599,Z2599⟩,⟨Z3579,(R Z7791 u46 46),Z3579,Z3579⟩⟩,⟨⟨Z859,(R Z5067 u87 87),Z859,Z859⟩,⟨(R u68 Z1860 68),Z5830,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z7167 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4230 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R Z5234 u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6739,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R Z7354 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4402,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨(R u112 Z2388 112),Z6905,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,(R Z7588 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z651 u79 79),Z4613,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R Z5671 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z7062,Z2647,Z2647⟩,Z3641⟩,⟨⟨Z911,Z5093,Z911,Z911⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z7199,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4274 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1185,(R Z5303 u87 87),Z1185,Z1185⟩,⟨Z2198,Z6767,Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z7398,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4480,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5472 u106 106),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u103 Z2444 103),(R Z6928 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3418,(R Z7649 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z707 15),Z4673,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1762 u106 106),(R Z5755 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2700 124),Z7092,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3713⟩,⟨⟨(R Z969 u87 87),Z5130,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1968,(R Z6154 u46 46),Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z7242 u92 92),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4157,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5178,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2025 103),(R Z6336 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2908,Z7290,Z2908,Z2908⟩⟩,⟨⟨(R Z275 u78 78),Z4334,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5353 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z6815,Z2246,Z2246⟩,⟨Z3105,(R Z7470 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R Z544 u79 79),(R Z4553 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u14 Z1510 14),(R Z5546 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6986 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R Z7738 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z729 15),Z4714,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1831 4),Z5803,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z7139,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4188,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R Z5208 u87 87),Z1093,Z1093⟩,⟨(R u112 Z2070 112),(R Z6690 u46 46),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2935 121),(R Z7332 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4366,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1334,Z5388,Z1334,Z1334⟩,⟨Z2321,(R Z6878 u46 46),Z2321,Z2321⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7523 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z595 u92 92),Z4589,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1580 96),Z5577,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2606,Z7038,Z2606,Z2606⟩,⟨Z3586,Z7834,Z3586,Z3586⟩⟩,⟨⟨Z875,Z5074,Z875,Z875⟩,⟨Z1865,Z5837,Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R Z7178 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4238 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1127 u94 94),(R Z5257 u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2140,Z6745,Z2140,Z2140⟩,⟨(R u57 Z2956 57),(R Z7359 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5423,Z1384,Z1384⟩,⟨(R u15 Z2414 15),Z6909,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3341,Z7597,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z657 14),Z4620,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨Z2659,Z7068,Z2659,Z2659⟩,Z3647⟩,⟨⟨Z916,Z5100,Z916,Z916⟩,⟨(R Z1945 u46 46),Z6000,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2786 117),(R Z7217 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4290,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R Z5312 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2210,Z6776,Z2210,Z2210⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7423 u92 92),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4489,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,Z5484,Z1470,Z1470⟩,⟨(R u112 Z2485 112),Z6937,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3427,(R Z7682 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u15 Z711 15),Z4679,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1773,(R Z5762 u106 106),Z1773,Z1773⟩,⟨(R u124 Z2707 124),(R Z7103 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3721⟩,⟨⟨(R u4 Z978 4),Z5137,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z6220 u46 46),Z1972,Z1972⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7251 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z3934 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4130,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z5156 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2004 103),(R Z6253 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u64 Z2877 64),(R Z7268 u46 46),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4306,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),Z5323,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,(R Z6789 u46 46),Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R (R Z7434 u92 92) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,Z4496,Z493,Z493⟩,⟨Z1487,Z5502,Z1487,Z1487⟩,⟨(R u112 Z2495 112),Z6943,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3462,(R (R Z7691 u92 92) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z716 15),Z4690,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1790 u39 39),(R Z5778 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2722 53),Z7116,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4167,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5186,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2030,(R Z6453 u94 94),Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z7298,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z281,Z4346,Z281,Z281⟩,⟨Z1288,Z5361,Z1288,Z1288⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6827,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7483 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4565 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z5557,Z1553,Z1553⟩,⟨Z2576,(R Z6998 u94 94),Z2576,Z2576⟩,⟨Z3550,(R (R Z7755 u46 46) u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4719,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1838 4),Z5813,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z7148 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4208 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R Z5223 u87 87),Z1101,Z1101⟩,⟨(R u57 Z2086 57),(R Z6727 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),(R Z7339 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4388,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1339 u94 94),Z5395,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,(R Z6891 u94 94),Z2342,Z2342⟩,⟨(R Z3258 u128 128),(R Z7553 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4601,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1640 96),Z5586,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2611,Z7050,Z2611,Z2611⟩,Z3595⟩,⟨⟨Z895,Z5082,Z895,Z895⟩,⟨(R u117 Z1905 117),Z5862,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),(R Z7191 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4249 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R Z5284 u87 87),Z1137,Z1137⟩,⟨(R Z2159 u46 46),Z6756,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),Z7383,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u92 92),(R Z5444 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6914,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3357,(R (R Z7639 u46 46) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z666 14),Z4633,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1726,Z5694,Z1726,Z1726⟩,⟨Z2666,(R Z7078 u46 46),Z2666,Z2666⟩,Z3690⟩,⟨⟨Z945,Z5109,Z945,Z945⟩,⟨Z1954,(R Z6088 u46 46),Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R Z7228 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z5163,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2011 103),(R Z6278 u46 46),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2892,(R Z7279 u46 46),Z2892,Z2892⟩⟩,⟨⟨Z228,Z4311,Z228,Z228⟩,⟨(R u57 Z1242 57),(R Z5330 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z6796 u94 94),Z2236,Z2236⟩,⟨(R u124 Z3092 124),(R (R Z7449 u46 46) u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z517,Z4505,Z517,Z517⟩,⟨(R Z1498 u94 94),(R Z5522 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6956,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3493,(R (R Z7701 u46 46) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z720 15),Z4695,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1808 103),(R Z5784 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2727 53),(R Z7126 u92 92),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4172,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5193 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2055 u39 39) u48 48),(R (R Z6556 u46 46) u94 94),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z2928 57),Z7302,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4354,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,(R Z5376 u106 106),Z1300,Z1300⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z6845 u94 94),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3158,Z7493,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),(R Z4573 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1567 15),Z5562,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2584,Z7022,Z2584,Z2584⟩,⟨Z3570,(R Z7760 u94 94),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),Z4732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1854 68),Z5826,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z7160,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4218 u87 87),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1114,(R Z5230 u87 87),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6734,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),(R Z7347 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4398,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,Z5407,Z1347,Z1347⟩,⟨Z2347,Z6898,Z2347,Z2347⟩,⟨Z3263,(R Z7574 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4606,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5667 u106 106),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2635,(R Z7057 u92 92),Z2635,Z2635⟩,Z3632⟩,⟨⟨Z903,Z5088,Z903,Z903⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5871,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2763 53),Z7195,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4265,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R Z5291 u87 87),Z1154,Z1154⟩,⟨Z2189,Z6761,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7388 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,(R Z4476 u106 106),Z440,Z440⟩,⟨(R Z1415 u32 32),Z5453,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6922 u94 94),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3412,(R Z7646 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4644,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1738,Z5704,Z1738,Z1738⟩,⟨(R u124 Z2694 124),(R Z7085 u94 94),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3708⟩,⟨⟨(R Z966 u87 87),Z5114,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1963,(R Z6130 u94 94),Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z7235,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5168,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2022 103),Z6316,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2904,Z7284,Z2904,Z2904⟩⟩,⟨⟨(R u14 Z248 14),(R Z4329 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1265 121),Z5336,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z6809,Z2241,Z2241⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7457 u46 46),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z535,Z4510,Z535,Z535⟩,⟨Z1507,Z5528,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6973,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,(R Z7734 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z724 15),Z4705,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1825 4),Z5792,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R (R Z7133 u46 46) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4184,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R Z5204 u87 87),Z1087,Z1087⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6618,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u121 Z2932 121),Z7317,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4362,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,Z5382,Z1311,Z1311⟩,⟨(R Z2318 u46 46),Z6871,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3205 u128 128),(R Z7516 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4585 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,Z5573,Z1571,Z1571⟩,⟨Z2600,Z7028,Z2600,Z2600⟩,⟨Z3581,(R Z7812 u46 46),Z3581,Z3581⟩⟩,⟨⟨Z864,(R Z5069 u87 87),Z864,Z864⟩,⟨(R u68 Z1862 68),Z5831,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7168 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4232 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1124 u94 94),(R (R Z5248 u87 87) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),(R Z7356 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,Z4403,Z387,Z387⟩,⟨Z1363,Z5413,Z1363,Z1363⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6906 u92 92),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3331,(R Z7589 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z653 14),Z4614,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1689 65),Z5674,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z7063,Z2648,Z2648⟩,Z3642⟩,⟨⟨Z913,Z5094,Z913,Z913⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R u117 Z2783 117),Z7202,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4281,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R Z5305 u87 87),Z1186,Z1186⟩,⟨Z2202,(R Z6769 u94 94),Z2202,Z2202⟩,⟨(R u57 Z3015 57),(R Z7400 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z456,Z4481,Z456,Z456⟩,⟨Z1447,Z5477,Z1447,Z1447⟩,⟨(R u112 Z2481 112),Z6929,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3420,(R Z7650 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z708 15),Z4674,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1763 u106 106),(R Z5757 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2701 124),(R Z7097 u94 94),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3716⟩,⟨⟨Z970,Z5132,Z970,Z970⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7244 u46 46) u92 92),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4158,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1036 53),Z5179,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2026 103),Z6337,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2909 u128 128),Z7293,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z4337,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1274 121),Z5354,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u48 48),(R Z6819 u94 94),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7475 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4556 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u14 Z1517 14),(R Z5547 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6989 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R Z7739 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z730 15),Z4715,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1833 4),Z5805,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R Z7141 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R Z5216 u87 87),Z1097,Z1097⟩,⟨(R u112 Z2071 112),(R Z6692 u46 46),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2936 121),(R Z7333 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4374,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5389,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2325,Z6884,Z2325,Z2325⟩,⟨Z3211,(R Z7525 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z599,Z4592,Z599,Z599⟩,⟨(R u96 Z1583 96),Z5579,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2607,(R Z7043 u94 94),Z2607,Z2607⟩,⟨Z3589,(R Z7837 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z882,Z5076,Z882,Z882⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z7179,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4239 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1128 u94 94),(R (R Z5273 u87 87) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,Z6748,Z2145,Z2145⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7366 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4407,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5426,Z1385,Z1385⟩,⟨(R u15 Z2417 15),Z6910,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3351,(R Z7601 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z658 14),Z4625,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1718,Z5679,Z1718,Z1718⟩,⟨Z2660,(R Z7071 u92 92),Z2660,Z2660⟩,Z3671⟩,⟨⟨Z917,Z5101,Z917,Z917⟩,⟨(R Z1946 u46 46),(R Z6014 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2787 117),Z7219,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4293,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1219 96),Z5315,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2212,Z6781,Z2212,Z2212⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7424 u94 94),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4490,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,Z5486,Z1471,Z1471⟩,⟨(R u112 Z2487 112),Z6938,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,(R Z7683 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z712 15),Z4685,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1779,(R Z5764 u106 106),Z1779,Z1779⟩,⟨(R u124 Z2709 124),(R Z7108 u94 94),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3726⟩,⟨⟨(R u4 Z980 4),(R Z5149 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6221,Z1973,Z1973⟩,⟨Z2859,(R (R Z7253 u46 46) u94 94),Z2859,Z2859⟩,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4132,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),Z5157,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2005 103),(R Z6254 u94 94),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2878,Z7269,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),Z4308,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u87 87),Z5325,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2224,Z6790,Z2224,Z2224⟩,⟨(R u121 Z3040 121),(R Z7441 u92 92),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4497,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1495 u94 94),Z5504,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2498 112),Z6946,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3465,(R (R (R Z7693 u46 46) u92 92) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z717 15),Z4692,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z1796 103),(R Z5779 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2724 53),(R (R Z7118 u92 92) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩⟩,⟨⟨⟨Z35,Z4168,Z35,Z35⟩,⟨(R u117 Z1056 117),Z5188,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z6454 u94 94),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u57 Z2918 57),Z7299,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4348,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1293,Z5362,Z1293,Z1293⟩,⟨(R u124 Z2276 124),(R Z6840 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7484 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4566 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,Z5558,Z1564,Z1564⟩,⟨Z2581,(R Z7005 u46 46),Z2581,Z2581⟩,⟨Z3563,(R Z7756 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4720,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u68 Z1848 68),Z5816,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z7149,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4213 u87 87) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R (R Z5225 u87 87) u106 106),Z1102,Z1102⟩,⟨(R u57 Z2089 57),Z6731,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z7340,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4389,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5396,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2344,Z6892,Z2344,Z2344⟩,⟨(R Z3259 u128 128),(R Z7561 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z644,Z4602,Z644,Z644⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R Z5663 u106 106),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2613,Z7053,Z2613,Z2613⟩,Z3596⟩,⟨⟨Z897,Z5084,Z897,Z897⟩,⟨(R u117 Z1907 117),Z5864,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R Z7192 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4250 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z5286 u87 87),Z1146,Z1146⟩,⟨Z2160,Z6757,Z2160,Z2160⟩,⟨(R u121 Z2981 121),(R Z7384 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u92 92),Z5445,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u112 Z2430 112),Z6917,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,(R Z7643 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z669 14),Z4634,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1729,Z5697,Z1729,Z1729⟩,⟨Z2667,Z7079,Z2667,Z2667⟩,Z3691⟩,⟨⟨Z952,Z5110,Z952,Z952⟩,⟨Z1957,Z6101,Z1957,Z1957⟩,⟨(R u53 Z2808 53),Z7229,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5164,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2012 103),(R Z6280 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2897,Z7280,Z2897,Z2897⟩⟩,⟨⟨(R u14 Z237 14),Z4314,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u57 Z1244 57),Z5332,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2237,Z6800,Z2237,Z2237⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7450 u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z522,Z4506,Z522,Z522⟩,⟨Z1499,Z5523,Z1499,Z1499⟩,⟨(R (R u112 Z2505 112) u128 128),(R Z6961 u94 94),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3495,(R (R Z7719 u46 46) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z721 15),Z4701,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1815,(R Z5785 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z7129 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4174,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5194 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z6560 u94 94),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u57 Z2929 57),(R Z7303 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4355,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,(R Z5378 u106 106),Z1302,Z1302⟩,⟨Z2295,Z6850,Z2295,Z2295⟩,⟨(R u64 Z3171 64),(R Z7502 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4574 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1568,Z5564,Z1568,Z1568⟩,⟨Z2585,Z7024,Z2585,Z2585⟩,⟨Z3574,(R (R Z7763 u46 46) u94 94),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R Z5057 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z5827,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z7161,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4221 u87 87),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1118,(R Z5231 u87 87),Z1118,Z1118⟩,⟨(R u121 Z2121 121),Z6736,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2946,(R (R Z7349 u46 46) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z377 68),Z4400,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,Z5408,Z1349,Z1349⟩,⟨(R u112 Z2376 112),Z6901,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u64 Z3266 64),(R (R Z7578 u92 92) u94 94),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4607,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5668 u106 106),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2639,(R Z7058 u94 94),Z2639,Z2639⟩,Z3633⟩,⟨⟨Z905,Z5090,Z905,Z905⟩,⟨(R u117 Z1914 117),Z5957,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z7197,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4266,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R Z5299 u87 87),Z1155,Z1155⟩,⟨Z2194,Z6764,Z2194,Z2194⟩,⟨(R u57 Z3012 57),Z7389,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4477,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1418 u60 60),(R Z5469 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u103 Z2438 103),Z6923,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3413,(R Z7647 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4646,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R Z1760 u106 106),Z5707,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2697 124),Z7089,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3710⟩,⟨⟨Z967,(R Z5128 u106 106),Z967,Z967⟩,⟨Z1965,Z6138,Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z7236,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5170,Z1023,Z1023⟩,⟨(R u103 Z2023 103),Z6318,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2906 u128 128),(R Z7287 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z251,(R Z4330 u106 106),Z251,Z251⟩,⟨(R u121 Z1268 121),Z5338,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6810,Z2242,Z2242⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7458,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4511,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u14 Z1508 14),Z5531,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6978 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,(R Z7735 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z725 15),Z4706,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1827 4),Z5794,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R Z7134 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4185,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R Z5206 u87 87),Z1088,Z1088⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6666,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u121 Z2933 121),Z7323,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4364,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,Z5384,Z1313,Z1313⟩,⟨(R Z2319 u46 46),Z6872,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7518 u46 46) u92 92),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4586 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1572 15),Z5575,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2601,(R Z7031 u46 46),Z2601,Z2601⟩,⟨Z3583,(R Z7823 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z869,(R Z5072 u87 87),Z869,Z869⟩,⟨(R u68 Z1863 68),Z5833,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z7173,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4233 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R Z5249 u87 87),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6743,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2954 57),(R Z7357 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z5414,Z1367,Z1367⟩,⟨Z2401,(R Z6907 u94 94),Z2401,Z2401⟩,⟨Z3333,(R Z7591 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z654 14),Z4616,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1698 65),Z5675,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z7064 u46 46),Z2649,Z2649⟩,Z3644⟩,⟨⟨Z914,Z5096,Z914,Z914⟩,⟨Z1931,Z5981,Z1931,Z1931⟩,⟨(R u117 Z2784 117),(R Z7205 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4282,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1203 u32 32),(R Z5308 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2204,Z6774,Z2204,Z2204⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7401 u94 94),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u14 Z459 14),Z4482,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1459,Z5479,Z1459,Z1459⟩,⟨(R u112 Z2482 112),(R Z6935 u92 92),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3422,Z7662,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z709 15),Z4677,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1764 u106 106),(R Z5759 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2703 124),Z7098,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3718⟩,⟨⟨(R u4 Z973 4),Z5133,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,Z6202,Z1970,Z1970⟩,⟨(R u117 Z2843 117),(R Z7245 u92 92),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5181,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2027 103),Z6340,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2910 u128 128),Z7295,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z277,Z4338,Z277,Z277⟩,⟨(R u121 Z1276 121),Z5355,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u60 60),Z6821,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7477,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4557 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,(R Z5550 u106 106),Z1518,Z1518⟩,⟨Z2560,(R Z6992 u94 94),Z2560,Z2560⟩,⟨Z3539,(R (R Z7744 u46 46) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1834 4),Z5807,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z7142,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4194 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R Z5218 u87 87),Z1098,Z1098⟩,⟨(R u112 Z2073 112),Z6715,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4381 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5391,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2328,Z6885,Z2328,Z2328⟩,⟨(R u64 Z3216 64),(R (R Z7527 u46 46) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4597,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1586 96),Z5580,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2608,Z7044,Z2608,Z2608⟩,⟨Z3591,(R Z7838 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z885,(R Z5078 u106 106),Z885,Z885⟩,⟨(R u53 Z1879 53),Z5856,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z7180,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4245 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1130,(R (R Z5275 u87 87) u106 106),Z1130,Z1130⟩,⟨Z2151,Z6749,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7367,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4413,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5427,Z1386,Z1386⟩,⟨(R u15 Z2420 15),Z6911,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3352,(R Z7619 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z660 14),Z4626,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1720,Z5681,Z1720,Z1720⟩,⟨Z2661,(R Z7072 u94 94),Z2661,Z2661⟩,Z3674⟩,⟨⟨Z924,Z5103,Z924,Z924⟩,⟨(R Z1948 u46 46),Z6046,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2788 117),Z7221,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4294,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1222 96),(R Z5317 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2215,(R Z6783 u94 94),Z2215,Z2215⟩,⟨(R u121 Z3036 121),Z7428,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4491,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1472,Z5487,Z1472,Z1472⟩,⟨(R u112 Z2489 112),Z6940,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3454,Z7685,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z713 15),Z4686,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1787 u39 39),(R Z5766 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2710 124),Z7110,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3729⟩,⟨⟨(R u4 Z982 4),(R Z5151 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6222,Z1974,Z1974⟩,⟨Z2865,(R Z7254 u94 94),Z2865,Z2865⟩,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z5159,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2008 103),Z6260,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u64 Z2879 64),(R Z7274 u46 46),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4309,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,Z5326,Z1235,Z1235⟩,⟨Z2225,Z6793,Z2225,Z2225⟩,⟨(R u121 Z3041 121),(R Z7445 u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4498,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1496 u94 94),Z5505,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6949 u94 94),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3467,(R (R Z7694 u92 92) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z718 15),Z4693,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1802 103),(R Z5781 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2725 53),(R Z7122 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4169,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z5189,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z6456 u94 94),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u57 Z2921 57),Z7300,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4350,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1294,(R Z5373 u106 106),Z1294,Z1294⟩,⟨(R u124 Z2278 124),(R Z6842 u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7491 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4569 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),Z5560,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2582,Z7006,Z2582,Z2582⟩,⟨Z3566,(R Z7757 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4729,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u68 Z1851 68),Z5823,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z7150,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4214 u87 87) u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1105,(R Z5226 u87 87),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z6732,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2943 121),Z7341,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4392,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1341,Z5404,Z1341,Z1341⟩,⟨Z2345,Z6893,Z2345,Z2345⟩,⟨(R Z3260 u128 128),(R Z7567 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z645,Z4604,Z645,Z645⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z5664 u106 106),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨Z2623,Z7055,Z2623,Z2623⟩,Z3613⟩,⟨⟨Z899,Z5086,Z899,Z899⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5865,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2761 53),Z7193,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4254,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5288 u87 87),Z1151,Z1151⟩,⟨(R Z2161 u46 46),Z6759,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z7385,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),(R Z4473 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),Z5450,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6919,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3373,(R Z7644 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4641,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1734,Z5701,Z1734,Z1734⟩,⟨(R Z2691 u60 60),Z7082,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3692⟩,⟨⟨Z958,Z5111,Z958,Z958⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R u53 Z2810 53),Z7232,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5166,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2016 103),Z6284,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2898,Z7281,Z2898,Z2898⟩⟩,⟨⟨(R u14 Z242 14),Z4322,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u57 Z1245 57),Z5334,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2238,Z6803,Z2238,Z2238⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7451 u94 94),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z523,Z4508,Z523,Z523⟩,⟨Z1505,Z5524,Z1505,Z1505⟩,⟨(R (R u112 Z2506 112) u128 128),Z6968,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3503,(R Z7720 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z722 15),Z4702,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1818,(R Z5788 u106 106),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z7131 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4175,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R (R Z5198 u87 87) u106 106),Z1076,Z1076⟩,⟨(R u103 Z2059 103),Z6592,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2930 121),Z7304,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4356,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R Z5380 u106 106),Z1305,Z1305⟩,⟨Z2310,Z6853,Z2310,Z2310⟩,⟨(R Z3183 u46 46),Z7509,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4581 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1569 15),Z5565,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2598,Z7025,Z2598,Z2598⟩,⟨Z3575,(R (R Z7764 u46 46) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z5058 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z5828,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z7164,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4224 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,(R Z5233 u87 87),Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R Z6738 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z7350 u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4401,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1353,Z5410,Z1353,Z1353⟩,⟨(R u112 Z2377 112),Z6902,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3317,(R (R Z7584 u46 46) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4608,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1659,(R Z5670 u106 106),Z1659,Z1659⟩,⟨Z2646,Z7060,Z2646,Z2646⟩,Z3637⟩,⟨⟨Z908,(R Z5092 u106 106),Z908,Z908⟩,⟨(R u117 Z1917 117),Z5958,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),(R Z7198 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4273 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R Z5302 u87 87),Z1182,Z1182⟩,⟨Z2196,Z6766,Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z7392 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4478,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5471 u106 106),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u103 Z2441 103),Z6924,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3417,(R (R Z7648 u46 46) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z706 15),Z4648,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1761,(R Z5753 u106 106),Z1761,Z1761⟩,⟨Z2699,(R Z7091 u46 46),Z2699,Z2699⟩,Z3712⟩,⟨⟨(R Z968 u87 87),Z5129,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1966,Z6140,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R (R Z7238 u92 92) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z5171,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2024 103),(R Z6334 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2907 u128 128),(R Z7288 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z264,(R Z4332 u106 106),Z264,Z264⟩,⟨(R u121 Z1270 121),Z5339,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,(R Z6814 u46 46),Z2244,Z2244⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7459,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4512,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1509,(R Z5543 u106 106),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6979,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,(R (R Z7737 u46 46) u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z728 15),Z4713,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1828 4),Z5795,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R Z7135 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4186,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R Z5207 u87 87),Z1090,Z1090⟩,⟨(R u112 Z2067 112),Z6668,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2934 121),Z7329,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4365,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1314,Z5386,Z1314,Z1314⟩,⟨(R Z2320 u46 46),Z6875,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7522 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4587 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1573 15),Z5576,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2602,Z7037,Z2602,Z2602⟩,⟨Z3585,(R Z7827 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z873,Z5073,Z873,Z873⟩,⟨(R u68 Z1864 68),Z5834,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7176,Z2753,Z2753⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4234 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1126 u94 94),(R Z5254 u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u106 106),(R Z6744 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2955 57),(R (R Z7358 u46 46) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4405,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,Z5417,Z1379,Z1379⟩,⟨Z2413,Z6908,Z2413,Z2413⟩,⟨Z3337,(R (R Z7593 u46 46) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z655 14),Z4617,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1706,Z5676,Z1706,Z1706⟩,⟨Z2658,Z7065,Z2658,Z2658⟩,Z3645⟩,⟨⟨Z915,Z5098,Z915,Z915⟩,⟨Z1937,(R Z5990 u94 94),Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z7212,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4289,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),(R Z5309 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2207,(R Z6775 u46 46),Z2207,Z2207⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7412 u92 92),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z464,Z4484,Z464,Z464⟩,⟨Z1469,Z5480,Z1469,Z1469⟩,⟨(R u112 Z2484 112),(R Z6936 u94 94),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3424,(R Z7674 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z710 15),Z4678,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1765,(R Z5760 u106 106),Z1765,Z1765⟩,⟨(R u124 Z2706 124),Z7099,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3719⟩,⟨⟨(R u4 Z976 4),Z5134,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z6218 u46 46),Z1971,Z1971⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7248 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1039 53),Z5182,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2028 103),Z6351,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2911 u128 128),(R Z7296 u92 92),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z4340,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),Z5357,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6823,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7479 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4558 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1519 14),Z5554,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2572,(R Z6995 u94 94),Z2572,Z2572⟩,⟨Z3540,(R Z7745 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z758,Z4717,Z758,Z758⟩,⟨(R u4 Z1836 4),Z5810,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z7143,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R Z5220 u87 87),Z1099,Z1099⟩,⟨(R u112 Z2076 112),Z6718,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2938 121),Z7337,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4382 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5392,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2330,Z6886,Z2330,Z2330⟩,⟨(R u64 Z3221 64),(R Z7528 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4598,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1592,Z5582,Z1592,Z1592⟩,⟨Z2609,Z7045,Z2609,Z2609⟩,⟨Z3593,Z7840,Z3593,Z3593⟩⟩,⟨⟨Z888,Z5079,Z888,Z888⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5858,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2757 53),(R Z7184 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4246 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z5276 u87 87) u106 106),Z1134,Z1134⟩,⟨(R Z2157 u46 46),Z6751,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7373 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4414,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5429,Z1387,Z1387⟩,⟨(R (R Z2422 u39 39) u48 48),Z6912,(R (R Z2422 u39 39) u48 48),(R (R Z2422 u39 39) u48 48)⟩,⟨Z3353,(R Z7627 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z663 14),Z4628,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1723,Z5683,Z1723,Z1723⟩,⟨Z2663,Z7074,Z2663,Z2663⟩,Z3675⟩,⟨⟨Z935,(R Z5105 u106 106),Z935,Z935⟩,⟨(R Z1949 u46 46),Z6070,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2789 117),(R Z7223 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4297,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1223 96),Z5319,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,Z6785,Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R Z7430 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4493,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,Z5495,Z1473,Z1473⟩,⟨(R u112 Z2491 112),Z6941,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3456,(R (R Z7688 u92 92) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z714 15),Z4688,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1788 u39 39),(R Z5767 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2715,Z7112,Z2715,Z2715⟩,Z3730⟩,⟨⟨(R u4 Z984 4),(R Z5153 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z6224,Z1975,Z1975⟩,⟨Z2869,(R Z7261 u46 46),Z2869,Z2869⟩,(R Z4122 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28219 ok28219)
