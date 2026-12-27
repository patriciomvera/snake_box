import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 91265773994022) (lf 90117)) (node (lf 1335331) (lf 1144026466142371916) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 124804099866638) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 6051252710184853962766) (lf 16980517101) (lf 16980517101))) (node (node (lf 1384601) (lf 126454441500774) (lf 990910677626060856) (lf 1384601)) (node (lf 12685025451) (lf 8486484157588052852788) (lf 12685025451) (lf 12685025451)) (node (lf 1071970524325265550) (lf 1022418281489170468) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 8560027921910960783380) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1026932871938015237) (lf 140750776565830) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 9371873843126332932172) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584825607806998102042) (lf 124809335308356) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140754603163886) (lf 120958896750614) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1270064576834265098) (lf 1135024762902249558) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 2072765) (lf 1080990361923141716) (lf 2072765) (lf 2072765)) (node (lf 131407277777063) (lf 7231799293808627335180) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309881) (lf 103364831199264) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204359) (lf 3252619) (lf 972880885416919088) (lf 1204359)) (node (lf 10773348927599102173188) (lf 981902377114878038) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1044953874296258756) (lf 137998642167828) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909415) (lf 792711605111881742) (lf 909415) (lf 909415))) (node (node (lf 11476787339) (lf 1026919680013271092) (lf 118759872987216) (lf 11476787339)) (node (lf 1062952877965000868) (lf 8412634134196832010298) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107619411) (lf 124805710594086) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 103364025892884) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 113258758045774) (lf 120960775340120) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 8855419052257054507084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087631) (lf 138003205521488) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 720660608143589402) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 1144039658134208517) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926021652528) (lf 9298239994716249522262) (lf 175926021652528) (lf 175926021652528)) (node (lf 132506789404901) (lf 7231862344203410636812) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227975) (lf 87967239110688) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 3506559) (lf 1153030368069730352) (lf 1220741)) (node (lf 1384489) (lf 1135039058096914544) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1130491477735243802) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 1153029266276384782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1679501) (lf 102263641767994) (lf 882809986878046270) (lf 1679501)) (node (lf 11142328850567661961254) (lf 1035930175722389562) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1761367) (lf 124806918438968) (lf 1761367) (lf 1761367)) (node (lf 140753864687800) (lf 972858889681436692) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 14429659287) (lf 1144027564110495822) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1144027563506171982) (lf 1515577) (lf 1515577)) (node (lf 193519952724000) (lf 140752723837016) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260687) (lf 140752253567002) (lf 3260687) (lf 3260687))) (node (node (lf 14832607393) (lf 1144046255204073479) (lf 14832607393) (lf 14832607393)) (node (lf 55531042021443) (lf 9372026978707803340900) (lf 55531042021443) (lf 55531042021443)) (node (lf 893003) (lf 1153022669072302092) (lf 893003) (lf 893003)) (node (lf 3260753) (lf 8560081973902582349860) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598033) (lf 113260301951054) (lf 120958897029176) (lf 598033)) (node (lf 12416524453) (lf 9298077846437966217268) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 882793496149786656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 1144016568389681157) (lf 891820483728162884) (lf 3288473615)) (node (lf 3557187603) (lf 8855464078357723643962) (lf 3557187603) (lf 3557187603)) (node (lf 118211594469526) (lf 16846127292) (lf 118211594469526) (lf 118211594469526)) (node (lf 208915598884972) (lf 1153009475603660822) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10268893333) (lf 138546787287045) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 9298239990318203011150) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705812644037) (lf 7305550241306580729868) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195173) (lf 7969786161343779700768) (lf 3195173) (lf 3195173))) (node (node (lf 105014166282383) (lf 927843788423544890) (lf 105014166282383) (lf 105014166282383)) (node (lf 98530627489893313900199942) (lf 124803965648908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 972854491634925580) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 140748494864420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3506539) (lf 120957419896870) (lf 286727)) (node (lf 11476967587) (lf 1026933975342153806) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 137998239514638) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 720654011073822734) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 138549069389948) (lf 1044936275599802424) (lf 1138699)) (node (lf 12684976269) (lf 8486529193584326639668) (lf 12684976269) (lf 12684976269)) (node (lf 44535523156041) (lf 90166597910564) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 7010555462912068419604) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1080976068271767557) (lf 1044943972181196870) (lf 10134659219)) (node (lf 103915996995749) (lf 1035940071327039564) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410684874907) (lf 140752723673156) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204511707326) (lf 1153025968278323222) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14698143899) (lf 1035947770123173978) (lf 14698143899) (lf 14698143899)) (node (lf 1040447) (lf 1144046255204073556) (lf 1040447) (lf 1040447)) (node (lf 1071984270166999206) (lf 1153006176397639692) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473723) (lf 855771895499833376) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3375485) (lf 140750106263600) (lf 1335435)) (node (lf 12148088997) (lf 1026940572411920474) (lf 12148088997) (lf 12148088997)) (node (lf 6107553867) (lf 1022405086409916438) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 828740402130911246) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 1080962875541815348) (lf 120960776110168) (lf 7453250302387237781643)) (node (lf 1062952877964951692) (lf 9371864826031473524794) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14430134467) (lf 124807187660848) (lf 14430134467) (lf 14430134467)) (node (lf 17248985321) (lf 990896381558767636) (lf 17248985321) (lf 17248985321))) (node (node (lf 10268876947) (lf 981897977524863054) (lf 127558113624158) (lf 10268876947)) (node (lf 12416606359) (lf 8855464088253328293964) (lf 12416606359) (lf 12416606359)) (node (lf 8523604047) (lf 15234482256) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 792718202181648410) (lf 3260681) (lf 3260681))) (node (node (lf 14832378011) (lf 1080990361923141637) (lf 14832378011) (lf 14832378011)) (node (lf 175925618933792) (lf 8855464095949909688410) (lf 175925618933792) (lf 175925618933792)) (node (lf 132506789404841) (lf 8560027917512914272268) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391821) (lf 1153040262600785952) (lf 3391821) (lf 3391821)))) (node (node (node (lf 122887) (lf 126452897726469) (lf 1044931877553176624) (lf 122887)) (node (lf 7046766631) (lf 837768492375031860) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 124809334964250) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192074417) (lf 78071634460686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 981886982408585274) (lf 891817186132803646) (lf 9961593089371192508422)) (node (lf 11142328850567259275278) (lf 8043744288718243676218) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 52232641372183) (lf 138001058086968) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 140747421237268) (lf 1024123) (lf 1024123))) (node (node (lf 14429708439) (lf 119855693643860) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 9298122896727891165262) (lf 12416622761) (lf 12416622761)) (node (lf 1876195) (lf 127558584336488) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 7010501426313609642016) (lf 3277077) (lf 3277077))) (node (node (lf 14832607373) (lf 1144052852877934716) (lf 14832607373) (lf 14832607373)) (node (lf 112713432342723) (lf 9372081023002843512934) (lf 112713432342723) (lf 112713432342723)) (node (lf 909355) (lf 140750105968652) (lf 909355) (lf 909355)) (node (lf 3490133) (lf 8560118002699601379364) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1106053) (lf 117658348077061) (lf 855785089639366712) (lf 1106053)) (node (lf 15637881001) (lf 9298086853637220974644) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 137999447359520) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 6789122476433113088020) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 927853678659469317) (lf 120959433048132) (lf 5435957261)) (node (lf 12148170915) (lf 9298194943326812946490) (lf 12148170915) (lf 12148170915)) (node (lf 5973401625) (lf 17181728956) (lf 5973401625) (lf 5973401625)) (node (lf 141304224522429) (lf 747680007824130070) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416393365) (lf 139646903238740) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 1026938369496236116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229124) (lf 5682263784414951669772) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 1153018272367902752) (lf 3162407) (lf 3162407))) (node (node (lf 105014031999119) (lf 1026922980225876026) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486189767) (lf 138003474382860) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056395) (lf 140746884366348) (lf 2056395) (lf 2056395)) (node (lf 3490145) (lf 140748494979108) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 990893084902883376) (lf 286739)) (node (lf 12013887651) (lf 1144027565653999694) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 124807187431444) (lf 7047094345) (lf 7047094345)) (node (lf 1941709) (lf 738668409583337486) (lf 1941709) (lf 1941709))) (node (node (lf 5033271307) (lf 837768495663366196) (lf 104466221875262) (lf 5033271307)) (node (lf 12685025421) (lf 9371981916323250487348) (lf 12685025421) (lf 12685025421)) (node (lf 7583965263) (lf 1044959919126413348) (lf 7583965263) (lf 7583965263)) (node (lf 7852564565) (lf 1153018271562596372) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403111059) (lf 1135019264605519877) (lf 1044953867785797712) (lf 10403111059)) (node (lf 101716973625493) (lf 8043744298613848326220) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224362949183415074970) (lf 1022435875957178438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249050865) (lf 82469680971798) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111115) (lf 1144034161046044762) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866527) (lf 9298140915524447191126) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243941) (lf 6789122472035066576908) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 1153025968949411872) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3473789) (lf 1153025970023153712) (lf 1597603)) (node (lf 1368103) (lf 1144034162723766362) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1022425977131155478) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 140750105985038) (lf 16040911055) (lf 16040911055))) (node (node (lf 1207006482449645572) (lf 1144013270459334708) (lf 127558114312296) (lf 1207006482449645572)) (node (lf 4228259879) (lf 8412643141396086767674) (lf 4228259879) (lf 4228259879)) (node (lf 981902380672499858) (lf 124806381568048) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443580601) (lf 882786896194338836) (lf 16443580601) (lf 16443580601))) (node (node (lf 810731505810817156) (lf 1035941173053407310) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259543) (lf 9298194953222417596492) (lf 12819259543) (lf 12819259543)) (node (lf 69825364418639) (lf 17180680272) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 103364428546074) (lf 3195149) (lf 3195149))) (node (node (lf 12684845197) (lf 1135033558861054054) (lf 12684845197) (lf 12684845197)) (node (lf 13624713411) (lf 9298194960918998990938) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 990888684440387596) (lf 15638241481) (lf 15638241481)) (node (lf 3359055) (lf 140748226543648) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171591) (lf 98966650789940) (lf 8560262124484747264048) (lf 1171591)) (node (lf 3825606697) (lf 9371783757939645825076) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 1022407286104293408) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1153054011731837160) (lf 1153040261392826382) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 113810124955787) (lf 1035930177937129530) (lf 104459913527358) (lf 113810124955787)) (node (lf 7583703081) (lf 9298122885732774887482) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038389123694614) (lf 107764756996164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 6125039690877872898070) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 125353251864660) (lf 2214797335) (lf 2214797335)) (node (lf 1515673) (lf 8855419053356566134862) (lf 1515673) (lf 1515673)) (node (lf 1876069) (lf 127558583386206) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 6789149504627947126816) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853200012) (lf 963869286907691060) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8412634141899923931268) (lf 1022405085738827788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 7305793435686459179020) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 855774094523088932) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646727) (lf 119857371365381) (lf 1153025970560024632) (lf 1646727)) (node (lf 483371) (lf 1080962874132299828) (lf 483371) (lf 483371)) (node (lf 52232104501263) (lf 138003474546720) (lf 52232104501263) (lf 52232104501263)) (node (lf 111830139851395718072385586) (lf 990879888884105236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 112155823800325) (lf 972885277960503364) (lf 9731956877)) (node (lf 1466515) (lf 9372080998813587701818) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 138001460625470) (lf 14564384921) (lf 14564384921)) (node (lf 9335178535360133824700) (lf 792716003158392854) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139161) (lf 981902375571374166) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 1026940568519524436) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 666609716033650700) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 990893083829141536) (lf 3408175) (lf 3408175))) (node (node (lf 855771900802154638) (lf 1144016570537721914) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 127008023044291) (lf 140752723214348) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 666610816484802574) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 8560081975002093977638) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 855787295105073200) (lf 1204357)) (node (lf 55528894308389) (lf 126454441230420) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 137998642053140) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 747675608838094862) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 927840488210939956) (lf 972886383780364358) (lf 9597722763)) (node (lf 15906349221) (lf 7600977394952135344186) (lf 15906349221) (lf 15906349221)) (node (lf 101553901283135817486237712) (lf 1022425978204897318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 8560117993903508357140) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 1144026464464650316) (lf 17181671504) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 9298122895628379537484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353243) (lf 138001997611078) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 1044917583902130198) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776331) (lf 1080989263820882020) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228325409) (lf 9371972927815693402198) (lf 4228325409) (lf 4228325409)) (node (lf 62129454227529) (lf 8560009903114404757516) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 1153029267484344352) (lf 3522881) (lf 3522881)))) (node (node (node (lf 172037) (lf 3383707) (lf 8560172052492199690288) (lf 172037)) (node (lf 11342766243) (lf 1144039660281905252) (lf 11342766243) (lf 11342766243)) (node (lf 14698537163) (lf 124804636852246) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913489) (lf 7305793436785970806798) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472331) (lf 918836587625283642) (lf 140753059151976) (lf 13758472331)) (node (lf 4228177935) (lf 9371873833230728282170) (lf 4228177935) (lf 4228177935)) (node (lf 12544182333624451366932) (lf 140754334122032) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248755897) (lf 891794096388620308) (lf 17248755897) (lf 17248755897))) (node (node (lf 1252047977019793414) (lf 1135020364855738446) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 104465954128022) (lf 9372081008709192351820) (lf 104465954128022) (lf 104465954128022)) (node (lf 5973352481) (lf 138003475005528) (lf 5973352481) (lf 5973352481)) (node (lf 3326221) (lf 120956614475802) (lf 3326221) (lf 3326221))) (node (node (lf 12684894357) (lf 1144040758250029158) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 9372081016405773746266) (lf 14161633475) (lf 14161633475)) (node (lf 8855486620552901755048) (lf 7305739392490930634764) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490127) (lf 6789194542823244169252) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204807) (lf 102265185058823) (lf 140752253747248) (lf 204807)) (node (lf 11879653543) (lf 8043699249423435006004) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097464516) (lf 1130504672277626912) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153054011731804336) (lf 1044913185855619086) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927828394321764486) (lf 1135009369000722437) (lf 120959030509630) (lf 927828394321764486)) (node (lf 131953274978448) (lf 8855419042361449857082) (lf 131953274978448) (lf 131953274978448)) (node (lf 118761685926086) (lf 16845865040) (lf 118761685926086) (lf 118761685926086)) (node (lf 2072701) (lf 7969714098252183502870) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 131948912214021) (lf 3825410069) (lf 3825410069)) (node (lf 11584834533905444192282) (lf 9371972923417646891086) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 64328208785445) (lf 140753059471464) (lf 64328208785445) (lf 64328208785445)) (node (lf 3244315) (lf 6789194540624220913696) (lf 3244315) (lf 3244315))) (node (node (lf 88521357615247) (lf 1080962877219536948) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 1022421578413490188) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 120955674951692) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 7305793448880598712356) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646725) (lf 125354929856612) (lf 891813886658396216) (lf 1646725)) (node (lf 1400971) (lf 8412679166894570913844) (lf 1400971) (lf 1400971)) (node (lf 113813078204559) (lf 1130531060557086752) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007219) (lf 6125057704176870785044) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 963882476215304197) (lf 140750642462788) (lf 11879456909)) (node (lf 31339638579221) (lf 8412643151291691417676) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844703002698) (lf 140752723623998) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902398014) (lf 828744800177422358) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707979) (lf 1080981567239487574) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 1144034160575987796) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 1153002877862707212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 855787294031331360) (lf 3424565) (lf 3424565))) (node (node (lf 270353) (lf 981896879556739148) (lf 270353) (lf 270353)) (node (lf 8486466154191170060422) (lf 124807187382286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029)) (node (lf 3457383) (lf 140750106181670) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 1044926379995037734) (lf 155653)) (node (lf 2617548835) (lf 113260301549646) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 137998239399950) (lf 5436416071) (lf 5436416071)) (node (lf 16175177933) (lf 6493974567954688507918) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646745) (lf 131951999623280) (lf 120958627856440) (lf 1646745)) (node (lf 11879669901) (lf 8855419039062914973748) (lf 11879669901) (lf 11879669901)) (node (lf 130855776895118) (lf 124807187562532) (lf 130855776895118) (lf 130855776895118)) (node (lf 1859763) (lf 1153011674492731412) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1026932874152804428) (lf 972886377472131142) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 963882476215369804) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 124807723860036) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118554302) (lf 103364160110614) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10671579283) (lf 1144031962022789206) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 1135033558256894036) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 675616915288408076) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 1044938478381236256) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3449251) (lf 120958896963632) (lf 1335431)) (node (lf 12148056227) (lf 1080981568917209174) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 990888684574605326) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 1026919677798285319) (lf 14765490256) (lf 13624270987)) (node (lf 1062946280492531852) (lf 8486421110491804434490) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6107586627) (lf 137999850127398) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 1044938477575929876) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 963883579015348302) (lf 140752254074968) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 9298140910026889052236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604059) (lf 15235514448) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 1153009475872096282) (lf 3178761) (lf 3178761))) (node (node (lf 10805797013) (lf 1144039658604183652) (lf 10805797013) (lf 10805797013)) (node (lf 175926021652512) (lf 9372026971011221946454) (lf 175926021652512) (lf 175926021652512)) (node (lf 15638257893) (lf 7305649320498383061004) (lf 15638257893) (lf 15638257893)) (node (lf 3260743) (lf 1044923081460154400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3539327) (lf 972874282441506864) (lf 1351813)) (node (lf 2751782949) (lf 1144046257351671920) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 124807187480602) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488242360368) (lf 990900779202691086) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171471) (lf 963872583764852794) (lf 8560172060188781084734) (lf 1171471)) (node (lf 11142328842870677880846) (lf 1080966172667183162) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 52232775721031) (lf 138001057972280) (lf 52232775721031) (lf 52232775721031)) (node (lf 134155989614776) (lf 1044956069761974292) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10671546515) (lf 117656670355540) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 8043744299713359953998) (lf 3825639465) (lf 3825639465)) (node (lf 827491) (lf 140754334449752) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 140747823890458) (lf 3178773) (lf 3178773))) (node (node (lf 12684796045) (lf 1144046255808168048) (lf 12684796045) (lf 12684796045)) (node (lf 55531042054213) (lf 9372081021903331885156) (lf 55531042054213) (lf 55531042054213)) (node (lf 892971) (lf 882808890453426188) (lf 892971) (lf 892971)) (node (lf 3375445) (lf 1153018272636338212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335897) (lf 113260301500423) (lf 103366441812024) (lf 335897)) (node (lf 15637749925) (lf 9371864822732938641460) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097415308) (lf 1130511269347491872) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958515) (lf 7969669061156398088212) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 1144016568860000314) (lf 891820484667686980) (lf 5435957263)) (node (lf 3959840803) (lf 9298185936127558189114) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 15235252318) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 738672808569372694) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805780631) (lf 138547391594580) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 9372026966613175435342) (lf 105016045559987) (lf 105016045559987)) (node (lf 134705812644005) (lf 639588118269378572) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 990888685782564896) (lf 3227941) (lf 3227941))) (node (node (lf 87421577519247) (lf 102265185271866) (lf 87421577519247) (lf 87421577519247)) (node (lf 98531217785703672605851654) (lf 137998105182220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 8560262104693537964044) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 972867685774458916) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 140748629196838) (lf 548871)) (node (lf 12013838499) (lf 1035941174596911182) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 140754333843470) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 990879888481452046) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 138549069316103) (lf 140749837156408) (lf 1006739467)) (node (lf 12685025445) (lf 9298185932829023305780) (lf 12685025445) (lf 12685025445)) (node (lf 5436465229) (lf 124805576261668) (lf 5436465229) (lf 5436465229)) (node (lf 8389566565) (lf 792714903646765076) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 1080976069681348684) (lf 140750776680518) (lf 10403094675)) (node (lf 99517816152213) (lf 1080976068271833164) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020867820241098) (lf 140754334285892) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249067261) (lf 882787996645490710) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627475) (lf 1080983766396960858) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 1144052852273938516) (lf 8523341883) (lf 8523341883)) (node (lf 1044962122311188646) (lf 6051252709085342334988) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506491) (lf 7969849211738563002400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3391869) (lf 855780691592855600) (lf 1597579)) (node (lf 15369314469) (lf 1035947771666677850) (lf 15369314469) (lf 15369314469)) (node (lf 6107521091) (lf 1130491477466808342) (lf 6107521091) (lf 6107521091)) (node (lf 17114734831) (lf 1153022669206519822) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 1080962875676033076) (lf 118759873036376) (lf 1155085)) (node (lf 3288686631) (lf 927843783457488954) (lf 3288686631) (lf 3288686631)) (node (lf 14430134419) (lf 138001327194160) (lf 14430134419) (lf 14430134419)) (node (lf 17248985305) (lf 855765299369590804) (lf 17248985305) (lf 17248985305))) (node (node (lf 99516071190675) (lf 1026933973798649934) (lf 17181671518) (lf 99516071190675)) (node (lf 12819308711) (lf 9298185946023162839116) (lf 12819308711) (lf 12819308711)) (node (lf 52232909938767) (lf 16845094992) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 990888685379911706) (lf 3293449) (lf 3293449))) (node (node (lf 10403094669) (lf 1080990361923141639) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 9298185953719744233562) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 1153011673955860492) (lf 15638257865) (lf 15638257865)) (node (lf 3440973) (lf 120957017243680) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 131950321729543) (lf 140749300170800) (lf 188423)) (node (lf 3288670245) (lf 8043618184630142189620) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 138003474497562) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419363505) (lf 1044913185855504398) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87420906365067) (lf 1026922978548154426) (lf 1153030369009254462) (lf 87420906365067)) (node (lf 1450033) (lf 8412679170193105797178) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1044959920468590648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 1153049057888632852) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 119852807913479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9371909873022863589454) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 138004280344680) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 7231862355198526914592) (lf 3293461) (lf 3293461))) (node (node (lf 846764701211852940) (lf 837768497341087796) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 125907840311491) (lf 9372081028500401651824) (lf 125907840311491) (lf 125907840311491)) (node (lf 811083) (lf 7231979437793722482700) (lf 811083) (lf 811083)) (node (lf 3424599) (lf 120958896865316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 117658348462166) (lf 990896383974686776) (lf 1187975)) (node (lf 8560118009301034123428) (lf 9371873829932193398836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523106831) (lf 1022435873407041568) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 7231844334202947633172) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 927853682350473292) (lf 107758448410692) (lf 3288604689)) (node (lf 12148170899) (lf 9371981919621785370682) (lf 12148170899) (lf 12148170899)) (node (lf 5973385241) (lf 17181925564) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 6789194535126662774806) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563877013) (lf 139646433132551) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150619963546) (lf 1080981565829988436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229092) (lf 5903624713299868942348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227943) (lf 846777895753285664) (lf 3227943) (lf 3227943))) (node (node (lf 720663361889681550) (lf 1035930179480633402) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127008023060679) (lf 124803965763596) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056363) (lf 1153049057351761932) (lf 2056363) (lf 2056363)) (node (lf 3514795) (lf 6789194543922755797030) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 828759094768107568) (lf 548899)) (node (lf 8338730055520019054755) (lf 117658348077140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 1022424877485293588) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 918833285130780677) (lf 120959433932868) (lf 1812062219)) (node (lf 15906349233) (lf 9298239976024551850036) (lf 15906349233) (lf 15906349233)) (node (lf 7583965261) (lf 140752723410980) (lf 7583965261) (lf 7583965261)) (node (lf 7852564533) (lf 7010591491709087449108) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 1135019265209892940) (lf 140751984590928) (lf 12013723795)) (node (lf 134702591025317) (lf 8412679180088710447180) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020317460381850) (lf 124809335324742) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291885296) (lf 140747555340310) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14698373275) (lf 1144034161180262490) (lf 14698373275) (lf 14698373275)) (node (lf 17114325151) (lf 9371927891819419615318) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498697) (lf 7231844329804901122060) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408193) (lf 882793493264105504) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7305793455477668479024) (lf 7158066364012550996100)) (node (lf 6912548903) (lf 1035953269224816740) (lf 6912548903) (lf 6912548903)) (node (lf 14698520779) (lf 137998776270870) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 7305766415188206534670) (lf 17114718415) (lf 17114718415))) (node (node (lf 1207006482650996740) (lf 918836583665713157) (lf 17181671612) (lf 1207006482650996740)) (node (lf 3288653839) (lf 8486430117691059191866) (lf 3288653839) (lf 3288653839)) (node (lf 46734814781461) (lf 124809335144496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443449529) (lf 7969876226739257507860) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237015) (lf 1080977169192976462) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 9371981929517390020684) (lf 12013854871) (lf 12013854871)) (node (lf 6376071249) (lf 17181728848) (lf 6376071249) (lf 6376071249)) (node (lf 3244301) (lf 140750106083354) (lf 3244301) (lf 3244301))) (node (node (lf 14832328845) (lf 1144040757645852677) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 9371981937213971415130) (lf 14161584323) (lf 14161584323)) (node (lf 15638241449) (lf 792710506539778060) (lf 15638241449) (lf 15638241449)) (node (lf 3408207) (lf 1153049058693939232) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1237127) (lf 98966650126343) (lf 1153040263674527792) (lf 1237127)) (node (lf 7046832169) (lf 7600977391653600460852) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849541) (lf 1022408385615937568) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445818464107210014896) (lf 120955809284110) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 711647915559436422) (lf 1080966174076698682) (lf 140750239694910) (lf 711647915559436422)) (node (lf 7583703057) (lf 9371909862027747311674) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 124807858847814) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 6493974572352735019030) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 126450682986501) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 9298140911126400680014) (lf 12416622761) (lf 12416622761)) (node (lf 59930430971941) (lf 138004279394398) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277079) (lf 7305658338692754096160) (lf 3277079) (lf 3277079))) (node (node (lf 990895282450497676) (lf 981883685417205812) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1026930679425286276) (lf 1130491476795719692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 990899679556829196) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 7969849213937586257956) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187973) (lf 119857371717722) (lf 882806687403638840) (lf 1187973)) (node (lf 352267) (lf 1135006070466052148) (lf 352267) (lf 352267)) (node (lf 100949364644900102929465414) (lf 124805307940896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056437) (lf 720657310548230164) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 112159112200268) (lf 8560262135479863541828) (lf 10805715087)) (node (lf 12550824099) (lf 927853679062138956) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 1022435875420307518) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089087) (lf 990888685111476246) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576596) (lf 1026938371845161046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 1035947767908483156) (lf 12685107381) (lf 12685107381)) (node (lf 65428391796839) (lf 990873291277369356) (lf 65428391796839) (lf 65428391796839)) (node (lf 3440943) (lf 828750298675085344) (lf 3440943) (lf 3440943))) (node (node (lf 855771350710796430) (lf 927853684028194892) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023109831) (lf 140754333827084) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194661) (lf 8559955861018387841038) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 1153018272770555942) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 882808892869345328) (lf 1335429)) (node (lf 10773132748219717271556) (lf 131951999451220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270277) (lf 124809334915092) (lf 14564270277) (lf 14564270277)) (node (lf 925807) (lf 747675609777618958) (lf 925807) (lf 925807))) (node (node (lf 10403029131) (lf 98964972666932) (lf 120959568150598) (lf 10403029131)) (node (lf 15906152589) (lf 918836584202731578) (lf 15906152589) (lf 15906152589)) (node (lf 1728595) (lf 91266109538342) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 882808890990297108) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 1144026463994478599) (lf 127550328914000) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 9371909871923351961676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 1044959921408114758) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 140747555454998) (lf 3416479) (lf 3416479))) (node (node (lf 120407194820747) (lf 1080989262411497479) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228259873) (lf 8855473100950141190230) (lf 4228259873) (lf 4228259873)) (node (lf 13282128667113555558440) (lf 1153009474932572172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 891800692518862880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3408255) (lf 1153029268558086192) (lf 303109)) (node (lf 15503532199) (lf 1080990365010231398) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 137998776385558) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 882783597659455502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758472331) (lf 927843786745823290) (lf 882809985938522174) (lf 13758472331)) (node (lf 7449600039) (lf 963872580610719802) (lf 7449600039) (lf 7449600039)) (node (lf 12544308436063486623764) (lf 124807187726392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 15638143161) (lf 120956211822612) (lf 15638143161) (lf 15638143161))) (node (node (lf 1252047976952643590) (lf 1144027563506122757) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 101167016493206) (lf 981897974504915022) (lf 101167016493206) (lf 101167016493206)) (node (lf 193520355442768) (lf 124809066037336) (lf 193520355442768) (lf 193520355442768)) (node (lf 3162383) (lf 84668704227354) (lf 3162383) (lf 3162383))) (node (node (lf 14832378005) (lf 1135039056419192944) (lf 14832378005) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 9298194966416557129828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 828739302619283468) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 846773497975144484) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335877) (lf 112160789856261) (lf 140749300285488) (lf 335877)) (node (lf 12416524455) (lf 8412634130898297126964) (lf 12416524455) (lf 12416524455)) (node (lf 990904631520952460) (lf 124807187529760) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153054011597586608) (lf 140747018584078) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1187857) (lf 1135009369605242938) (lf 140752253861950) (lf 1187857)) (node (lf 1466419) (lf 9298140900131284402234) (lf 1466419) (lf 1466419)) (node (lf 118761685926038) (lf 124809066807384) (lf 118761685926038) (lf 118761685926038)) (node (lf 1711436586065756268) (lf 990879889018322966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 131950321729620) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 8855473096552094679118) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 5903597691702104670220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 846773497706709024) (lf 3277083) (lf 3277083))) (node (node (lf 105014166282395) (lf 1135006072748081204) (lf 105014166282395) (lf 105014166282395)) (node (lf 56630151028807) (lf 1022424876948422668) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941675) (lf 76972122832908) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 8560172045895129923620) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253521) (lf 126454441230341) (lf 120958627741752) (lf 1253521)) (node (lf 12550758563) (lf 9298122882434240004148) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 140752723378208) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 7231862348601457147924) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 963882476215304199) (lf 1153049061109858372) (lf 11879587985)) (node (lf 29140480991253) (lf 8486430127586663841868) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002650) (lf 1022425980218163268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544365527102) (lf 828744801116946454) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1270046982567772170) (lf 1080981565829988359) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548469) (lf 1080989262411497556) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 5903633720499123699724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506485) (lf 103364831084576) (lf 3506485) (lf 3506485))) (node (node (lf 10805829785) (lf 1035940075085283404) (lf 10805829785) (lf 10805829785)) (node (lf 8486466157489772093574) (lf 138001326915598) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693645) (lf 675618015739559950) (lf 7315693645) (lf 7315693645)) (node (lf 3178857) (lf 1153029267886997542) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 140748629082150) (lf 90119)) (node (lf 87650737709102135901454371) (lf 963883580558852174) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973286983) (lf 124809334865934) (lf 5973286983) (lf 5973286983)) (node (lf 1974509) (lf 7231844330904412749838) (lf 1974509) (lf 1974509))) (node (node (lf 1646761) (lf 131951999639664) (lf 1044956072177893432) (lf 1646761)) (node (lf 12684976293) (lf 9298140896832749518900) (lf 12684976293) (lf 12684976293)) (node (lf 130855776862350) (lf 1022424878559035428) (lf 130855776862350) (lf 130855776862350)) (node (lf 1728691) (lf 6789194534027151147028) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1035940071326973957) (lf 120959567380550) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 981896874993287244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733439131) (lf 138001863393348) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754603163838) (lf 140750106050582) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 10671579275) (lf 1144031962157006934) (lf 10671579275) (lf 10671579275)) (node (lf 516155) (lf 1144040757645852756) (lf 516155) (lf 516155)) (node (lf 131407143297191) (lf 675616916227932172) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 140750106132512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3187075) (lf 103365904941104) (lf 1597575)) (node (lf 15369281699) (lf 1135024764445753430) (lf 15369281699) (lf 15369281699)) (node (lf 5302231115) (lf 1044916485665652756) (lf 5302231115) (lf 5302231115)) (node (lf 1040495) (lf 792711606051405838) (lf 1040495) (lf 1040495))) (node (node (lf 11476885643) (lf 1026919680147488820) (lf 12617236560) (lf 11476885643)) (node (lf 1062952877965000844) (lf 8855355991966666555450) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 6107586579) (lf 1044959919260631078) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 140750106034196) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 981897974504865797) (lf 1044953867785846872) (lf 10182981044251920580612)) (node (lf 12819308723) (lf 9371927886321861476428) (lf 12819308723) (lf 12819308723)) (node (lf 6376054863) (lf 16846127184) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 1153011674895384602) (lf 3211529) (lf 3211529))) (node (node (lf 10805797005) (lf 1144039658134208519) (lf 10805797005) (lf 10805797005)) (node (lf 175926021586976) (lf 9372081014206750490710) (lf 175926021586976) (lf 175926021586976)) (node (lf 16175145191) (lf 738667310071709708) (lf 16175145191) (lf 16175145191)) (node (lf 3342663) (lf 140748226428960) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 113258757996549) (lf 120958090870832) (lf 1613957)) (node (lf 3288670247) (lf 1144052854421438588) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1022424877887946778) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312604388730732592) (lf 1153030365788028942) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5301739535) (lf 963872583899070522) (lf 1153029269497610302) (lf 5301739535)) (node (lf 11142328850567661961230) (lf 1135009369000935482) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 52232775720983) (lf 124809335210040) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753059381432) (lf 140752253517844) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 118208171532435) (lf 117656804573268) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 8412679181188222074958) (lf 3825639449) (lf 3825639449)) (node (lf 843875) (lf 15235514462) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1153049058291286042) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 1144052852743716988) (lf 14832279693) (lf 14832279693)) (node (lf 55531042086981) (lf 9298240003512342544486) (lf 55531042086981) (lf 55531042086981)) (node (lf 909411) (lf 103363488907276) (lf 909411) (lf 909411)) (node (lf 3424597) (lf 7231952429390097743908) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 113260301967438) (lf 140750106329144) (lf 598057)) (node (lf 12416589993) (lf 8043708256622689763380) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 1130512368859136032) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 1153003977911222292) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1144016568389681159) (lf 8560181070686570725444) (lf 2214731789)) (node (lf 1482931) (lf 9371972912422530613306) (lf 1482931) (lf 1482931)) (node (lf 5973401685) (lf 16845865054) (lf 5973401685) (lf 5973401685)) (node (lf 208915598835820) (lf 7305658333195195957270) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12416393367) (lf 138547525812308) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 9372081009808703979598) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 639588119208902668) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 792721501656055840) (lf 3260709) (lf 3260709))) (node (node (lf 105014032031895) (lf 963872585442574394) (lf 105014032031895) (lf 105014032031895)) (node (lf 113812943986883) (lf 1022435872064864268) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859787) (lf 1044956069225103372) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 8560262117887677497380) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 846777896827027504) (lf 155659)) (node (lf 11476983971) (lf 1080977170870698062) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 1153009475066789902) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812045835) (lf 139648581017726) (lf 104466221760574) (lf 1812045835)) (node (lf 11879620749) (lf 9371972909123995729972) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 90168208523300) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 990888684977258516) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 1080976068271767559) (lf 120960775290960) (lf 12013707411)) (node (lf 103916265447589) (lf 1135019264605585484) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020867820241050) (lf 124807857963078) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304359002353) (lf 891795195900248086) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14698111123) (lf 1135026961791287386) (lf 14698111123) (lf 14698111123)) (node (lf 12819325087) (lf 8412697199984778100822) (lf 12819325087) (lf 12819325087)) (node (lf 1071983720075411622) (lf 6125039685380314759180) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522875) (lf 990896382364074016) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3416479) (lf 990896383437815856) (lf 1335443)) (node (lf 15369412773) (lf 1080983767940464730) (lf 15369412773) (lf 15369412773)) (node (lf 6107521035) (lf 124807187447830) (lf 6107521035) (lf 6107521035)) (node (lf 16175194319) (lf 855787292823371790) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 1135006071070359604) (lf 140751985410136) (lf 1206973497100812292)) (node (lf 4228259883) (lf 7896134307331279798330) (lf 4228259883) (lf 4228259883)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 17248985273) (lf 8560145015501272629268) (lf 17248985273) (lf 17248985273))) (node (node (lf 12147925139) (lf 1035941170838618117) (lf 140753059414120) (lf 12147925139)) (node (lf 12819308695) (lf 9371972922318135263308) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451415) (lf 127558583386192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 1153018271965249562) (lf 3326217) (lf 3326217))) (node (node (lf 12684845205) (lf 1080990363466727526) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 9371972930014716657754) (lf 4765294659) (lf 4765294659)) (node (lf 15638257833) (lf 846773496364531724) (lf 15638257833) (lf 15638257833)) (node (lf 3457357) (lf 1044956070567280672) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 138547391594503) (lf 990910677089189936) (lf 319495)) (node (lf 3825541157) (lf 8486340042399976734772) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 137999044821018) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347121) (lf 140747018469390) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113809185431691) (lf 1026922978682372154) (lf 972881979022901310) (lf 113809185431691)) (node (lf 401449) (lf 8486466146488078221370) (lf 401449) (lf 401449)) (node (lf 103367511432038939215151126) (lf 140752723574840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 6493947550754970746902) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 119855827861588) (lf 1253401) (lf 1253401)) (node (lf 1515701) (lf 8412697195586731589710) (lf 1515701) (lf 1515701)) (node (lf 1859779) (lf 17181728988) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 738678305187987488) (lf 3162391) (lf 3162391))) (node (node (lf 990879889287708812) (lf 918833290633904180) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125907840344261) (lf 1022398488668962828) (lf 125907840344261) (lf 125907840344261)) (node (lf 811051) (lf 7969849200743446724620) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 140750106165284) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253511) (lf 117658348077063) (lf 855785090578890808) (lf 1253511)) (node (lf 1400875) (lf 981883680853753908) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 1130522264463933472) (lf 52232238784527) (lf 52232238784527)) (node (lf 811059) (lf 720657309608706068) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 927853678659469319) (lf 1044942872669454404) (lf 5436088337)) (node (lf 1532083) (lf 9298239979323086733370) (lf 1532083) (lf 1532083)) (node (lf 12691760790363645214744) (lf 1022424880303865918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513900345131196) (lf 846773497035620374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416458905) (lf 139647037456468) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 1135024762163740756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 7231952427191074488352) (lf 3309863) (lf 3309863))) (node (node (lf 855771900802187414) (lf 1080966175754420282) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 118211393151171) (lf 137998105296908) (lf 118211393151171) (lf 118211393151171)) (node (lf 1663147) (lf 6051198666989325418510) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 846773498109362214) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 119857371365460) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 882786899080019988) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 846767998940528654) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 918833285130780679) (lf 140750643232836) (lf 2885902347)) (node (lf 15906250893) (lf 9372026952319524274228) (lf 15906250893) (lf 15906250893)) (node (lf 7583965257) (lf 124807187578918) (lf 7583965257) (lf 7583965257)) (node (lf 7852433461) (lf 828743700665794580) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 1135019265344110668) (lf 14764720208) (lf 14161207443)) (node (lf 103915996881045) (lf 8486466156383682871372) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053766861) (lf 138003474858054) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 120956346155030) (lf 3162371) (lf 3162371))) (node (node (lf 102815008776339) (lf 1035953265466703877) (lf 102815008776339) (lf 102815008776339)) (node (lf 139650796044446) (lf 8486529212276024311894) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273498665) (lf 720652911562194956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 990899680899006496) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3539325) (lf 882802289357127728) (lf 1089541)) (node (lf 6912532515) (lf 1080989265498603620) (lf 6912532515) (lf 6912532515)) (node (lf 13758980235) (lf 1022435872735952918) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788341966) (lf 855761999895183374) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9731940491) (lf 918836587491065914) (lf 127555966140510) (lf 9731940491)) (node (lf 4228259855) (lf 8855364999165921312826) (lf 4228259855) (lf 4228259855)) (node (lf 48933972254741) (lf 140749300326448) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248887001) (lf 8560172037099036901396) (lf 17248887001) (lf 17248887001))) (node (node (lf 1252013892092182534) (lf 1080977169327194190) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819161239) (lf 9298239989218691383372) (lf 12819161239) (lf 12819161239)) (node (lf 6376071201) (lf 17181925456) (lf 6376071201) (lf 6376071201)) (node (lf 3260685) (lf 1153025968546758682) (lf 3260685) (lf 3260685))) (node (node (lf 14832607387) (lf 1144040758115811430) (lf 14832607387) (lf 14832607387)) (node (lf 13624729795) (lf 9298239996915272777818) (lf 13624729795) (lf 13624729795)) (node (lf 16175145161) (lf 1153018271025725452) (lf 16175145161) (lf 16175145161)) (node (lf 3440975) (lf 7231871364596804927524) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1368199) (lf 102265185058821) (lf 120958090985520) (lf 1368199)) (node (lf 7046897705) (lf 918833285667848244) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629957) (lf 1022413883174158368) (lf 130306960629957) (lf 130306960629957)) (node (lf 1085498367919587504) (lf 1044956069359321102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600770206283894702214) (lf 1080966172666970119) (lf 990910678028714046) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 8412697184591615311930) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 12617277520) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 6789122477532624715798) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 126452763508820) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 9371927887421373104206) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 17181728862) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162395) (lf 747685504442744864) (lf 3162395) (lf 3162395))) (node (node (lf 990895282853150860) (lf 1026919681690992692) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1026932878448541828) (lf 738667312957390860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 882782499087351820) (lf 1941731) (lf 1941731)) (node (lf 3359067) (lf 990896382632509476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253509) (lf 119857371365383) (lf 990899682509619256) (lf 1253509)) (node (lf 1400995) (lf 1144013269855010868) (lf 1400995) (lf 1400995)) (node (lf 100949364581849158054887438) (lf 137999447474208) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007267) (lf 8560009907512451268628) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 112155823800327) (lf 120959433162820) (lf 11879456911)) (node (lf 12550824083) (lf 7896134317226884448332) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 124807321206846) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 792716004097916950) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 1035945568885194757) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 1080983764853276756) (lf 1548475) (lf 1548475)) (node (lf 65427989127207) (lf 666609716973174796) (lf 65427989127207) (lf 65427989127207)) (node (lf 3457327) (lf 8560118000500578123808) (lf 3457327) (lf 3457327))) (node (node (lf 1318945) (lf 112160789921868) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1022405085873045518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389533805) (lf 1153002877996924942) (lf 8389533805) (lf 8389533805)) (node (lf 3506533) (lf 8560118003799113007142) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 891816092124102704) (lf 1597573)) (node (lf 10773348921001831055364) (lf 138549069316180) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012101) (lf 138003474448404) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 98961684070407) (lf 108864268386374) (lf 13624254603)) (node (lf 15906349197) (lf 7896125300132025040954) (lf 15906349197) (lf 15906349197)) (node (lf 5839167571) (lf 137999850012710) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 972880883537870868) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 1144026464598868044) (lf 17180639312) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8412697194487219961932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553297944780) (lf 140754334302278) (lf 138553297944780) (lf 138553297944780)) (node (lf 3514795) (lf 1153049058022850582) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 1080989263955099748) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825606689) (lf 9298194958719975735382) (lf 3825606689) (lf 3825606689)) (node (lf 13282160193960348811304) (lf 6125057699778824273932) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260741) (lf 8560181050895361425440) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3441023) (lf 891809488611885104) (lf 565253)) (node (lf 15503515811) (lf 1135033560538775654) (lf 15503515811) (lf 15503515811)) (node (lf 14698504387) (lf 140754333909014) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992464) (lf 882783598598979598) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187981) (lf 927843786880041018) (lf 7969876249829001691198) (lf 1187981)) (node (lf 7449600015) (lf 981886979388637242) (lf 7449600015) (lf 7449600015)) (node (lf 12544308434414017740820) (lf 1022424879901212728) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753864818904) (lf 81370169344020) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 118207768879251) (lf 1144027563976278094) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954029718) (lf 1080977167783460942) (lf 104465954029718) (lf 104465954029718)) (node (lf 193520355442720) (lf 138003205570648) (lf 193520355442720) (lf 193520355442720)) (node (lf 3211535) (lf 140747823775770) (lf 3211535) (lf 3211535))) (node (node (lf 12684894349) (lf 1135039056553410672) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 9371981942711529554020) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 828739303558807564) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 7231916400593078714404) (lf 3211601) (lf 3211601)))) (node (node (node (lf 204817) (lf 112160790323276) (lf 103366441697336) (lf 204817)) (node (lf 15637749927) (lf 8486421107193269551156) (lf 15637749927) (lf 15637749927)) (node (lf 1062962225558880396) (lf 138001327063072) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974965) (lf 1153049057485979662) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1135009369000722439) (lf 140750239809598) (lf 1140973581)) (node (lf 3959857203) (lf 9371927876426256826426) (lf 3959857203) (lf 3959857203)) (node (lf 972895731106496662) (lf 138003206340696) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065756268) (lf 720658410059857942) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 131948912214023) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 9298194954321929224270) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 6051171644292049518604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359011) (lf 7305703374689027883040) (lf 3359011) (lf 3359011))) (node (node (lf 88521357582479) (lf 1144013272002838580) (lf 88521357582479) (lf 88521357582479)) (node (lf 56630151012419) (lf 882782501033508876) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958115) (lf 1044912086343876620) (lf 1958115) (lf 1958115)) (node (lf 3490139) (lf 1153029267752779812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384593) (lf 126454441484390) (lf 101161378644024) (lf 1384593)) (node (lf 12550758539) (lf 9371909858729212428340) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895174) (lf 140754333990944) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056403) (lf 7305649324896429572116) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079378060) (lf 963882479503720524) (lf 120959567265862) (lf 792721505079378060)) (node (lf 31339638464533) (lf 8855365009061525962828) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844702937114) (lf 124807723745348) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457101795695841518534718) (lf 891816090379272214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1270064574753816586) (lf 1080981567373705302) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091061) (lf 1135032458745249876) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 6051207673089068548108) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 972880884343177248) (lf 3178809) (lf 3178809))) (node (node (lf 10805829777) (lf 1080976071359070284) (lf 10805829777) (lf 10805829777)) (node (lf 8486466157489704943750) (lf 1022424877082640398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501005) (lf 1153003977508569102) (lf 8389501005) (lf 8389501005)) (node (lf 3211625) (lf 891803991993270310) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 8560262118987189125158) (lf 155655)) (node (lf 11208532131) (lf 981897979068366926) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 138003474399246) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 7305631307199385174030) (lf 16980484325) (lf 16980484325))) (node (node (lf 7379454317793767374980) (lf 138549069316101) (lf 140752253812792) (lf 7379454317793767374980)) (node (lf 11476967565) (lf 9371927873127721943092) (lf 11476967565) (lf 11476967565)) (node (lf 1071970524325265550) (lf 1022425978070679588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1126034062429536434) (lf 846773496901402644) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3422773267) (lf 1035940073407561804) (lf 140752253927494) (lf 3422773267)) (node (lf 101716973740197) (lf 1026932871938080844) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 1044959921273897028) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061709118554302) (lf 855766398881218582) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12550660251) (lf 1035947767908483077) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 1135039055815114836) (lf 8523341883) (lf 8523341883)) (node (lf 1071984270166999238) (lf 1153003977374351372) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3440955) (lf 7231979448788838760480) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1044938479454978096) (lf 1204363)) (node (lf 125906229436579) (lf 1144031963700510806) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 140752723279892) (lf 6107537483) (lf 6107537483)) (node (lf 909391) (lf 1153018271159943182) (lf 909391) (lf 909391))) (node (node (lf 13624369291) (lf 1035926877187244037) (lf 17181409360) (lf 13624369291)) (node (lf 1062952877562298508) (lf 9298077849736501100602) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698602707) (lf 140752723427366) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 7231979442191768993812) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 981897974504865799) (lf 140751984640088) (lf 83418980840614172431630340)) (node (lf 12416606375) (lf 8486529206778466173004) (lf 12416606375) (lf 12416606375)) (node (lf 8523604055) (lf 6644547664) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 846773497304055834) (lf 3227913) (lf 3227913))) (node (node (lf 12684894363) (lf 1144039658738401380) (lf 12684894363) (lf 12684894363)) (node (lf 1441185969377509408) (lf 8486529214475047567450) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 132506789404873) (lf 738667311011233804) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 990910676015448096) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 119855827861509) (lf 96763332132912) (lf 1105927)) (node (lf 3825541159) (lf 7527109350565335220276) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 137999044706330) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363561) (lf 120955809169422) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5301723147) (lf 981886982274367546) (lf 891817185193279550) (lf 5301723147)) (node (lf 11142328850567661928462) (lf 1144016568389894202) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 48934106488855) (lf 138003474743352) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 1044916484390502420) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 119852807913477) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 8855401038958056620110) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 811043) (lf 16846127198) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 6493992592248802672672) (lf 3227925) (lf 3227925))) (node (node (lf 14832607381) (lf 1144052852273938439) (lf 14832607381) (lf 14832607381)) (node (lf 97926681115941660810297348) (lf 9372026979807314968678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 103363489021964) (lf 909387) (lf 909387)) (node (lf 3473749) (lf 990893084097576996) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 10604290132) (lf 7231979461982978293816) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 8855364995867386429492) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139599) (lf 124805307826208) (lf 44535523139599) (lf 44535523139599)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 972885277557784644) (lf 3288473613)) (node (lf 12550840499) (lf 8855473085556978401338) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 127558584074344) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224653533) (lf 747680006884605974) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563877015) (lf 139646433132549) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 981902372551442516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705543946405) (lf 1152999579327774732) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309861) (lf 8560081971703559094304) (lf 3309861) (lf 3309861))) (node (node (lf 105014032031887) (lf 981886983952089146) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393167559) (lf 124809334849548) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859755) (lf 140752253452300) (lf 1859755) (lf 1859755)) (node (lf 3473761) (lf 1044956070835716132) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 828759093828583472) (lf 548875)) (node (lf 12013854883) (lf 1135020366399242318) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1130491477332590612) (lf 5973352521) (lf 5973352521)) (node (lf 2072813) (lf 7231862345302922264590) (lf 2072813) (lf 2072813))) (node (node (lf 2885787659) (lf 139648581034110) (lf 972881985733853246) (lf 2885787659)) (node (lf 15906250917) (lf 9298194940028278063156) (lf 15906250917) (lf 15906250917)) (node (lf 44535523155985) (lf 124809335046180) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 792714904586289172) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 1080976069815566412) (lf 118753564754000) (lf 14161191059)) (node (lf 103916265447573) (lf 1144026463994544204) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126020867820175514) (lf 138001997496390) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249067249) (lf 120956346040342) (lf 17249067249) (lf 17249067249))) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 8855419057754612645974) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 6493974566855176880140) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 855771896439357472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3441021) (lf 855780692532379696) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1135026963469008986) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 1022424877619511318) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 103363623239694) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 1144013270325116980) (lf 14765490270) (lf 9887797105876965343236)) (node (lf 3288686607) (lf 8043708259921224646714) (lf 3288686607) (lf 3288686607)) (node (lf 14698569875) (lf 96763667677232) (lf 14698569875) (lf 14698569875)) (node (lf 16443580633) (lf 1153025968144105492) (lf 16443580633) (lf 16443580633))) (node (node (lf 12147957909) (lf 1035941170838618119) (lf 140753058463838) (lf 12147957909)) (node (lf 12416508055) (lf 8855473095452583051340) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451407) (lf 138004279394384) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 828746999200677914) (lf 3178765) (lf 3178765))) (node (node (lf 14832328853) (lf 1135033558256893957) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 8855473103149164445786) (lf 13356277955) (lf 13356277955)) (node (lf 16175145189) (lf 792710505600253964) (lf 16175145189) (lf 16175145189)) (node (lf 3490125) (lf 140752253616160) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 98966650126341) (lf 972874282844225584) (lf 581639)) (node (lf 7046766629) (lf 9297996781644673400884) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 140752723329050) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419314353) (lf 972855591146553358) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113810124972175) (lf 1035930177802911802) (lf 120959030394942) (lf 113810124972175)) (node (lf 925745) (lf 8855401027962940342330) (lf 925745) (lf 925745)) (node (lf 103367511405016791359471638) (lf 124807724630084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 693636811356061718) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 125351037140997) (lf 1677910037) (lf 1677910037)) (node (lf 1515689) (lf 8486484171881704013902) (lf 1515689) (lf 1515689)) (node (lf 1859747) (lf 17181925596) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 1153011675298037792) (lf 3211543) (lf 3211543))) (node (node (lf 990895282853200020) (lf 98966650388532) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 918844288368394372) (lf 1022399588180606988) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 1153025967607234572) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 7231979450987862016036) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384583) (lf 117658348478550) (lf 8560145035292481929272) (lf 1384583)) (node (lf 352291) (lf 1026919677798547508) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 124809335013408) (lf 43435743043599) (lf 43435743043599)) (node (lf 679987) (lf 7969714097152671875092) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 927853682484691020) (lf 140750642348100) (lf 5436219409)) (node (lf 1466531) (lf 9372026955618059157562) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 104460249071678) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 7010555464011580047382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14563942553) (lf 981902375437156438) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 1144031961552699476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 828750297735561248) (lf 3359023) (lf 3359023))) (node (node (lf 855771900802187406) (lf 1135009371282964538) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127007486173379) (lf 1044959917515800588) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444023323630321834) (lf 7231790287708884205582) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391845) (lf 7969786164642314584102) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1153022671488221232) (lf 1138821)) (node (lf 55528894275619) (lf 125354929586260) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270279) (lf 81370504888340) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 7305658328797149446158) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033385995) (lf 918833289090400308) (lf 108864268271686) (lf 5033385995)) (node (lf 12684927117) (lf 9372080995515052818484) (lf 12684927117) (lf 12684927117)) (node (lf 7583965201) (lf 1022424878693253158) (lf 7583965201) (lf 7583965201)) (node (lf 2072821) (lf 990893083023835156) (lf 2072821) (lf 2072821))) (node (node (lf 12013756563) (lf 1144026463994478597) (lf 127558113624144) (lf 12013756563)) (node (lf 134702322458773) (lf 8855401037858544992332) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853197) (lf 124807858077766) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 140752253534230) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 1035953267547095140) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228325425) (lf 9298185951520720978006) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243913) (lf 990879888347234316) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473729) (lf 8560172043696106668064) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106501) (lf 3359103) (lf 990899681972748336) (lf 106501)) (node (lf 10847144904496058220550) (lf 1135032461027147876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198019) (lf 124809334931478) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 855762000834707470) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 918836583665713159) (lf 17181409374) (lf 1155211)) (node (lf 4228210703) (lf 9298086856935755857978) (lf 4228210703) (lf 4228210703)) (node (lf 12544308436063486623812) (lf 140752723509296) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248886969) (lf 1153029266679037972) (lf 17248886969) (lf 17248886969))) (node (node (lf 10256777027746147745798) (lf 1135020364721520718) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104465954128038) (lf 9372026965513663807564) (lf 104465954128038) (lf 104465954128038)) (node (lf 6376005665) (lf 124809335472216) (lf 6376005665) (lf 6376005665)) (node (lf 3293453) (lf 1153029267081691162) (lf 3293453) (lf 3293453))) (node (node (lf 10805747853) (lf 1144040757645852679) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 9372026973210245202010) (lf 14161600707) (lf 14161600707)) (node (lf 16175145129) (lf 7231952416195958210572) (lf 16175145129) (lf 16175145129)) (node (lf 3457359) (lf 8560036937906308562980) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 102265185673274) (lf 1044956071641022512) (lf 1630343)) (node (lf 11342766245) (lf 7896125296833490157620) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1022418281220735008) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731837104) (lf 140752253468686) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927820697673220230) (lf 1080966174210916410) (lf 972881979425620030) (lf 927820697673220230)) (node (lf 16174686353) (lf 8486484160886587736122) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 15235252304) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 720658409120333846) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 126452897726548) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 9298185947122674466894) (lf 1531963) (lf 1531963)) (node (lf 59930162274341) (lf 17181925470) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195163) (lf 1153012774809681952) (lf 3195163) (lf 3195163))) (node (node (lf 88521357615255) (lf 1035926880945750068) (lf 88521357615255) (lf 88521357615255)) (node (lf 1026932878649892996) (lf 138001326899212) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056429) (lf 1153029266142167052) (lf 2056429) (lf 2056429)) (node (lf 3391835) (lf 1153025969217847332) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384581) (lf 119857371734106) (lf 1153029269094957112) (lf 1384581)) (node (lf 1532075) (lf 8043744285419708792884) (lf 1532075) (lf 1532075)) (node (lf 100949364644900102929465358) (lf 1044959918857977888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007251) (lf 1153009475469443092) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 112159246417996) (lf 140752253911108) (lf 10805715085)) (node (lf 1482805) (lf 8043708269816829296716) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 138001460740158) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 1153018271696814102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 1035945571099918422) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 1135026961187029076) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 8559955859918876213260) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 1153022670414479392) (lf 3375413) (lf 3375413))) (node (node (lf 270361) (lf 963882481047224396) (lf 270361) (lf 270361)) (node (lf 8486430125394151096454) (lf 1130491476929937422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 6124994650483552600078) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 855787294433984550) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 103365904826416) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 139648580960340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 124804502634516) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 846773496498749454) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 98965106884660) (lf 140750777450566) (lf 10403045515)) (node (lf 846773498378748044) (lf 8043699252721969889338) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107603027) (lf 124809335062566) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 120958896734228) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801122323) (lf 113258623828046) (lf 140753058463824) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 8486484170782192386124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087639) (lf 124809065988176) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 6493974574551758274586) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1135032459349426276) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441185969377509408) (lf 9371981935014948159574) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 13282160193960214593576) (lf 7010501415318493364236) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3162439) (lf 120957017128992) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155205) (lf 3473791) (lf 891809489551409200) (lf 1155205)) (node (lf 1035920284480454790) (lf 1144040759793533030) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 1022405086678351898) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 8560172033800502018062) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758505101) (lf 102263507550266) (lf 990899682912272446) (lf 13758505101)) (node (lf 11142112670088564097038) (lf 1026922976333430842) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 12544308436063486509076) (lf 101161714188344) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140753864818872) (lf 140747421122580) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10671562903) (lf 1144027563506122759) (lf 10671562903) (lf 10671562903)) (node (lf 104465551376534) (lf 1135020364117213262) (lf 104465551376534) (lf 104465551376534)) (node (lf 193520355377184) (lf 1044959922616074328) (lf 193520355377184) (lf 193520355377184)) (node (lf 3244303) (lf 1044956070164627482) (lf 3244303) (lf 3244303))) (node (node (lf 14832377997) (lf 1144046255673950320) (lf 14832377997) (lf 14832377997)) (node (lf 55530505150531) (lf 9298240002412830916708) (lf 55530505150531) (lf 55530505150531)) (node (lf 1007725) (lf 8560117989505461846028) (lf 1007725) (lf 1007725)) (node (lf 3244369) (lf 792723699739787300) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335889) (lf 113260301500421) (lf 972880885953790008) (lf 335889)) (node (lf 11879653541) (lf 8855355988668131672116) (lf 11879653541) (lf 11879653541)) (node (lf 1062970472097464460) (lf 1022424878290599968) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 958563) (lf 5903633724897170210836) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 1135009369739460666) (lf 1153049060707205182) (lf 2214731791)) (node (lf 3557187619) (lf 8486529196882861523002) (lf 3557187619) (lf 3557187619)) (node (lf 118761685827734) (lf 15235514556) (lf 118761685827734) (lf 118761685827734)) (node (lf 208915598884980) (lf 8560009908611962896406) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5972959257) (lf 131950455947348) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 9371981930616901648462) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076771388835266596) (lf 7231763265011608305676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457315) (lf 792721500716531744) (lf 3457315) (lf 3457315))) (node (node (lf 105014166282391) (lf 918836589168787514) (lf 105014166282391) (lf 105014166282391)) (node (lf 56630687948871) (lf 1022425976460066828) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 140746884251660) (lf 2056431) (lf 2056431)) (node (lf 3539291) (lf 120957285564452) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646737) (lf 126454441230343) (lf 140749837041720) (lf 1646737)) (node (lf 11879669925) (lf 8412697181293080428596) (lf 11879669925) (lf 11879669925)) (node (lf 113813011087502) (lf 1022408385884373028) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056371) (lf 990882087907393556) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 981896874993221637) (lf 108857960038470) (lf 1204243)) (node (lf 64325255864341) (lf 9298086866831360507980) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696388194831515674) (lf 1022435875822960708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 972880883672088598) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1270064576834265106) (lf 1135024762768031830) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 16980091061) (lf 1144039658134208596) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777095) (lf 6493929530858903093260) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 120958896832544) (lf 3277113) (lf 3277113))) (node (node (lf 88521290481808) (lf 1135019266887614540) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 78071970005006) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1153006176531857422) (lf 16175177957) (lf 16175177957)) (node (lf 3228009) (lf 1153030367398641702) (lf 3228009) (lf 3228009)))))))
set_option maxRecDepth 524288 in
private def p34577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fcc2238902a507177c328476390421d8a940c9a3134e021a93fc67b0bbe19cc2d78653051615aa93ec6d30dae0e5293dc2d7010d49e68a083a0a4ef05c404346dba28a1a342e086daa4eb129c1db83f4a4e71b5428785e10e1149c692985110bde12bc256827904ea00ca937c18722a30dd48a8526d85ea0bcc904526b8f1a1e6c3ef46fb8d9a148c37d526981f607fa3e5c8230f951ee63f587b89007185c29686a51005499e3cd878c8ff320543fc51d78ba2475c3c446fb870e1bea932c3f30b0d498e41b87830def1b2c37b866906b549863f2853ca4bf45dc414525d8bae174c1c98708a4b7128428f84f8a4b320b43f247b190721ec28eec54523b9495e351861d0de9495607a80d4a4a717943408510a4a30f7c2bc524f8b2218fa926c42f08b1492e36b913706da44e417982f524191d564128754a37746ec03351378dae17b413d827d226d1ece402882d0f651e063f08780a493180c32852478c2e1bd2922c8070ba1490e3158700a483181421c9226a4171b5c34282f305ea482c289471b8e3620aa91fc48d0c8147be36684270bfa47ba91ed2090bdd48c60c39230a47709dc1ba80c1054948e641c87d4a46f1b2c37d52358c461bea919c62b0e0d45be8b787b08fd318b48d1471d8e3a1fa28eac6d705da4752266c4e5099948c636b82ed071a0da2917c6d707221c22916d1c30edd48ae0618482a453052419f52278c5a17ba912c43b086e00ca911c6cb0db648868f2921f8d961a8c30e86f68afb15142be521d8a9618c41f9858ca43710bc8f852198bfa1b9634686e4a293097412b856a9007452437a47218e42200c2e852178ba220a441c8802a42b152c2a7823e8fbb1c743ee52138bfa484629786cb241e1b6c41487210faa20dc8b6520f8a5e10a431186cb0cba198437a916909f11f5e41687d6a41b10fc905c43d0065482621a84310065481e37a9169a2d21f5a902c0a70772046401952038fee20f2900c6670de947fe2a6854f006547f635285310de947ee41887ad902a1eb28fcc63f23ef20ac416880ea3eb44fc40651f38ede20e440651f18c22468a8f7c83b0e361f5c41b872110521b6c33084f8a3db185c8f5c6cb0ded47a62a4860b2345479e0a48338a3cb470c41b51e38d0a13823fbc8230fed478613882c0a3bf0dd41b35147a28e17428eec3df0af9476e3fc88150f99476607c82d8a37f1bf48df82c0a3af205440351d5871a0d9a8e9c0c1054d47462e185cf0c820abc23b51cf893a132a8e6c4a72397052427046f58d961bd28e4c7d510721e9a8e3c271059e0b028e2c7d5238720e441451c1902a1dd2164c6cb04e20e2c16486fd237f1dd440a883ea37b042409851bb90161ca28dcc2f10d0e045419c51b7875e0fda2c0c0550b0208fa191c04304ae081c1174319863219e41914181894e14320bfc181001a05fa82fc10f021a1a1a02dc05f00b602340564e9d85ca0ce217cce9d05f2417a8dad1b51eb209547b351b584a2094c7ba51b3808205a404351b18a9616142f751af8d360c728d6c057076a10bc1fa51ab80aa09d411f51a9a34617bc36a81a0a34f096412b82a0a34b46947cb84091f454696208840d1f25468e36b82770bdd4686318919f885e17ba8cec05504b6021a8cdc4330bdd466602b8419010d465e7d9863b1f49465634d83208ec3209c3b0519382da07fa8c8c00f000a000403383e10e461e7e412879ea31f1c848c6c8290dc5462e13b82a703660db28c4c6d10c0e1a743765187a30e1b8c41487210f0620641ad85cd0ce1461e2de85c3230b19c41ad9183903a208c3c3518180f613ca8bfc7af0ba21c74404517d893a1394265517b832e066c019514d894e1b548a68513087a0fda8bbc8390f0545ce8b5853aa2df20e43f151698e3620ea89ad1350a2544ee1f68032975f1b2c1c5862504e21bec8ad835e9737052426d4b2f94762f1c89d882910561c8438d87b10faa20dc3f28b8122ee1b2c8b98b2f22d22ebc24f916d22de2e6c5ad51698daa145c8b45173a2ee1b2c8b99145175e06245cd8b5b0c46122c37d853f08ee0e0c0fa80c303dd45ce2138425175e2d6c0c48b9aa27744ec5e28bc70d962e0434686dea2771a5c5e38a3b0d96183c368838122ee1bc489d87d70e3620ec8b951798da2183c1c086970dd945c6272853aa2d3062436591770a1e143421c84a722d1453e2a48568a27b1d44410873e973745dc365913d17361a948a7513da27a457c5d7513da2ee1b2c89e866709f2171c8b851778a4614a42938baf16b62e6c8bac6d5031245328b9c62522e30e2437d516f82ea062427d8baea27b1b2c37a85c7227945b6365862308521bd433384f8a2d32e6c5ad86a50c461bd289dc6cb0a322ebc291913b22d11e661d2871f8e3e1e628b5d13f0fc545a628c851b175e2cbc21384f8a2cf1b842e1835aa2cb0f2c01951638452021a8b0c6d5094e10e4285515f8daa45328aec6cb0df21bec32e85bb0db9456e41d9159905a1e128abc2dd06b54556245853aa2a71b2c3ea87d70e421c6c414883b0db616ec37a515184ee0daa8a7c6250de9453621c914b894e144a8a4c5d11076451e4168804a28b1b3424f84f8a2870ebc20a869907a545063c8913f907220da89ec4f92277127c5c051398a221a141b651378a2244d625684af006544ce1da83fca263149421283df08e5) (ReplayFast.packedGroup 6 0x31406382dd11b60e3493740c5818a39f21eec1f500e6010400b8069058a1dbc41c8791042e0f742aa8ead078237ca1eec0730082005c03480451bde0f047534303807e010c136827106b20a9a063c8ad03ea26c431080c706064afc1ee43038606164c1e18073002e01a402290c31c7e0f060f080d2818f4b1416580c704e60b143b78771107220b43c888050e76085e17e839e81232a8434d88ad01220f046c08216878301cc00b80690781085e2ca8217018e165410b8273256e26c4310807700d2006c11f8091008a15a44cf8aa125821a6c45689630d12150c426803f006a010c3398db70242368c0338725258a209c1658731058a1dcc411881d091e0f1425980b31b5236745ea85750ce1123e02180451fb902462ca8217008a15a44cf8aa1256e4b044d8869b115a00fc3398d93258a0b2c3108da304e6031c162876f0ee220e441687910f0a201439d82fd073e024424780ed01ca15546ee40918d3622b439d896302420bf4426803f006a019c39288270e6202441e284b50aaa02cc6cc4091807e01140488bdd1b860d6c1acc37511b502462a18035008a024404680b306b217ec46d85d106ea334239dc543008235dc048873b0aaa155c61285d08e77150c0208045182a3ad42a985d0818f031c73e4595a56e26c4550869b115a258c0228569133e0104021859504323a047ed84b51fca1acc1a18fc8842f2a8434d88ad042e360439d4d93915a360616e88db0d8f00fc02182770d8d085e039801700d2085c1e0c3c11cf2035a1e0c3c1007e010c6ae80e51c010f0601f80432575085e550869b115a258c0228569133e213401f8035042e36046c982fd023e123c1e283c1096a155400a871710421ccc0588d999b7e1acc6f1448f80e600fc00b8069008a19442f0862d126e035c22e8e3b091e244a6c9c041008a35dc0728dd09b0300fc02280df01ba364c2aa8d988e774af40228569133e2a8495b92c10d36258c34486730e76360495b89b115421a6c4568963008a15a44cf884d006a36dc090811f00ce1c8c3928825104e1c5439880ad007e00d402180451b4236741e08235002936de0398041002e01a40218ded120e035c23d86509b03368c181c8ad042e213401f8035008a0c0c17e8121023e019c3918725104a209c38a874d0e62005405683c11b9636dc19681351b013a6e02180451f6a3f6c2bb8fd89ba339ac2aa8e749b470e0c1c4923313891cee95e80450ad2267c55092b725821a6c45689630d1219cc444873b07ba0e0c1c2926f11b51cee4d8884d007e00d4034801d008601e439380c908ca0fdc483812100ce1c944138731015a36a46d185771b390f764d8884d007e00d4034801d008a01e410b83030242047c03387230e4a2094413873b0e2a1cc40648015015a11941ee83c107ee3742181c84d008200d40228d77015a1cc4413872500ce0d141818e9b0aaa3a8a181c3750606236c3bb86cf04e220e43c1835aa58b00fc02186532587178c1514d77808200fc0228d770aaa35ba960c9b112c64afe0228593078643ea95ed2b700d2006c03b823ea577037c06e8d8a8e4f010401f80350086011439f873b10422094393872f00ce04846b68e7b078a02ba95cc043008a164c1e18fdaa56f18a432852958c521622550c6731542490c4e2529187060d041c7834d11b622b4367827105ba0e7c1ad9283a2ee1e42550caa11cfb24dc73cc62d0ca11f563ea88390fc614ea685d1c908912a8629486cb0d7e0d041c49235106e20e43c8865b05960e82483c04100863a0473e85771cf115a62a485688dc71b2c136827711b60e2c37e82dd107645641ad45698d3216bc2b446c786ea0a9a339c6730d8e00fc02285e908ba342c48946c78ce600fc02292830b4a163c55086d30d8e17a436b85f90d1611743718d0b120e22d41c392228dc71a2c2fc8543123225a41e286e32566156a69ac8150fe5342e69a8d0b088e2fca2bcc61d0af130f6410872700cd2c9e59380668ce719cc94892830b6e177c32b8c3d252a31f293cc06724f2086a95ac55d0dba4ace3f88823105d4ac626b81f0a52b4a5c68e86c08f9f1f3c6a1c8250e9934760b69294987b177c2f4805100ae120495886bb187a34746a1481b905a206c3384d1d9a6a34742358c0a9a8719f4029805709ba248c6a184c71a3930f60298c3ca5630154029867f06751ca639480668e8b209c3a252af80ce02b4956d28f0e494aae0808136a54f1b4c95392a98a3e14842918b4aa54f1b5436992a596862e4c2928b549687149c2948b42a5471a4c950c823253f2074338529d904a1cea94dc6a70996476c2bc528f904e1cc263ed28f18f94a660a4833aa52f05bc94ac0fb010d4a4e2d78650a523177c942c5b50ca149fe05e82a4954333ac3398aa10d824a3c93f816f18f949fe947867315421afc2da85b724fe31f42f485df0cae34d494280fb010e46640288d1d0902302c235892aa51f34d429b8d56a51b1cc4413874ea517148c5c65289877a12da943c067043a49e63b087249543177c55086568e531ca4092880b0e912a8655081c91a9d2a8693f9283250a1aec6a18d35059616942da83410bd22a841eb927908bd2c9e5938726a4f314e40e08c7c964f20843df4aa197e634d436985e90dae11746858447164e2a84596838724f2487a942cd350bd2011401f845d1a16)) (q (ReplayFast.packedGroup 6 0xb741ad8445a31e1e0a221d2c505960e0c2fc8041008a1a3c3648eb7073f1b7417e8303906a1c7c1d04217a56e26d2048c4d30d0d01a603480910b4a26c40228569133e19cc6d183db115a18842f285e70b1e00fc0218045054e117448983590bf61a4c2a186cf04e20b741ad87830f1220e440a87ed100e156c2e8844508862f82034c30300d201142b4899f0122163c2a186731b460f6c45686930d8e236c367827105ba0d6c3c188390fda15742fd8913008a00fc021845d08c617b40e082a680d30f6c0228569133e22b434986731b460244181858f0a8600fc02186c711b61b3c13882dd06b61e0c41c87ed00d20a8c15485ed0382118448985fb103a156a034c6731b46236c3678271115a0b741ad8789102a201c3ba878310721e440228569133e086434980910b4a26c4310807700d2006c11f830303ea163c2a1803f0596192410b82c5073e0d041a284b30e9a155c38144b38ce6368c46d86cf04e222b416e835b0f0620e43f680450ad2267c34980910b1e150c4268041007e00d435787310ab63acc6b78eb10bf6103c06e83dc86070c0c247c8ad07b71a6c1ed4303808a15a44cf83030d2619cc6d18043091e12cc2a08fc3073a3d3a2a0c03f00860a8c2ba82770f06236c41c82dd0eee0c02259c0450ad2267c34982f7012219e43588963100a010c0228f4b1f7a0e747e2448f808a15a44cf86930ce6368c181807700d202442d2801b047e26c42a1803f0966123c37185c30b7e17042fd891308ba10bc2198937131a22242a0890705b60bb446d835b0f1a258c3cd8521093e1f7c27c454180861aec3b78f491fa614e47e844b3812219240228569133e1a4c03b80690b4a006c11f86790d620cec19b84b301861cc42ca87268967258c04886b10cf20b2c0228569133e1a4c17b86731b4616944d8858f0f2a244c1e284b2860701142b4899f060615642ab803f00861504371c7310ce6368c04885a51362188403b8069003608fc0228569133e150c01f86490dc6241c16d82ed11b61b3c138835b0f12205440387038ba2108c22e85ef12260a0422284431b891b8e1ed88ad1362150c35d8bdd0e06271436586a30dc60b6c342832905da136c46d896312fe09c41ad849d0e751b8e38189c5111226c435186cb0c4201dc034801b047e48a44bf8c150a4e1b8a60ac5ef084649bc46d827105ba475c1ad4bdd87b622b42a1876f11111cc63398da300ee01a404885a5003608fc4d880450ad2267c2a1803f0cf21a6c3588963115a0cdc1e287311225241e1ed88ad0d82241c19b4bd58d9e09c41ad82c5154347043c4476f864a1dbc24d8686903b0f144b14805878a244c3cac8ad0ce6368c03b80690122169400d823f136201142b4899f0a8600fc19b873188ba10cc4c6849f10090c0e3398da300ee01a404885a5003608fc4d880450ad2267c00e807906061cc43ca86571ff618b4159893707ee40d423590328f2b0b2c1ed87950d2622b23cac58f0a86010402283db115a08643a6881d1cd631847c39291042e0bec19289c50f2a1a1c351882309364a7a3a6c3db115a010402286c10e9a3a9c17e90668e9b22b42a1803f008a241c16d82ed11b61b3c138835b0f0620e43f6855b0bf6244c22e8433131a22244b1849f0e99241e03a801900d21a1c19d849b09aa1dbc0a5481d87b6213435d8907064a2074343490781be010401f8035008a42ec7538dcb217a055c04580ad081e031240ec49b115a2016444876f871a1d3413888da8e9b0e341c988db138a1b3c16e86a323091cee8c186708e63030c03b80690122169400d823f0cf21ac419b833b0e4e18b42ca4727936201a400e804500f224dc1fb888902920e4c4bf89c50a620f7c8714595911201a400e807902920fe424243038606258a1edc04100860f6a181c6731b4602442d289b10b1e01142b4899f0d221654181803f008615069618656860701040218303115a0f6e1728540860701cc16589b10c4201a401f8017008a0864181891307b61174702842f01ad0f6e4d8884d00e6010401f8035002e01a400e804500f2244c22e842f126e0fdc06b8e391bde357c1ed815701ca0f72181c6910a8617ec2ad87ed10721dbc18145958b1e011434d86b1115a1654259839d20ed165602080451cd60bf47b644b38a8601cc01f801700d201142ca876f10721fb42ad85fb1226117421784b28b2b1884181c3030589164e41c876e8aeb010401f8043054609b413b88db0d9e0d6c16d82dd115a15061a6831e8967035c72043c1878a3402063c243194903169568066812319cc0228569133e2a84344869b12c64adc2ca8091018a22b406384b31b460f02259c03f0086038c06e8da4878301dc034801b047e26c495c801d00f20f041e284b3120e39e41fb44b38242047c426803500ce1c8c412874d007e010c1ee8889026a367c0ef8d7c878301dc034801b047e26c495c884d007e0074021804500f2368474d808b07ee1c9c23280c8818f4adc4d8862100ee01a400d823f008a15a44cf8aa112c619cc344869b0b2a024406292b9115a36dc09081f5109a00d46d192c506060b2c162876f10721f8c06383c5096a0f041ee80e90a810f7603392ad01650f06039803f002e01a40218d5d0782367a063c073002e01a402180451c1e0f047e740c5936222b496282cb1b46188418183dd1112) (q (ReplayFast.packedGroup 6 0x44c22bdc5450af50e7e367839e9013012c95545798a8a15e2400c2651a39150636585408fe31b3492d47ef8c22474a1afc6cf06bd156e2a1855a824700e4091421d8076087210fc03b043d086e01d821a878f00f41e340b1806e02c2056c037015902be01b80ae816700dc0594137809604da09dc04b027504e60258138826b012c09a41278072049a064c049019108de0268236844300ec1104125807204921f1c04f07c50f8602783e08df31b2c37c47a9905a1ea23f5c82d0fdd1cb641c872c8e5720e43954015901600523cec80b0f391d9640587648e6b202c39a474190161d023e0c80b0f811e8e40587a28e2f208438b476b90421daa3a8c8210ea11d1e41087468f4320843d047c98fd61f223d7c7eb0f5d1f8640a9244840b205410247c5902a204a3bcc8230ef11e9641187c48f1f208c3f8476d8f1e1e923b4c7e110011d9e3f0876c8ebf1f843b34757904e1d5a38ac8250e291d7641287688ce3207c338472d903219c22e8c8090ba108163af82048e571d7410240678e5a019a392c72b00cd1c8e39280668e331c8c03340158e32005238bc717002938fe1e285fb0d22113c05582a7042a157a71bc6cb24690d6e367835a86bb1b3c1ae43618d9e0d82370c6c90dc11bf636586fc89fb1b3427e45018d9a140227cc6cd09f113ee36684fa89ff1b3427f455d8a8615722afc5430abd2636302898c9c1f014492a4e058a964a52700c6030aad37ce308923a8ce71b443394def80ae49d26f6c6d722a1378e36b926e9bbb1b4c9194dd18da6490a2c0c2590b01372e2a491489b8b01048de4dc380ae46da6dbc62323f936a636a914a83031b540c0423f80aa08fa1fcc05707f10ff602b83fc87ef015c1fb43f580ae0fd21fdc05707f5369602b91328e0b1b4c38247078da61c1a380c6d30e011c2636987088a1f1b54287450d8daa14321b7c6d706dd144e36a85128a171b5428545118daa1442109c54f04250eee2a683ba81af014406b458d8a9616320a5c0530295036602880d881a7014406940d580a20352098c041026115ae2a4856a8adb15242b6458b8a96162a2c4c54b0b11161e2a58586845f010c11743d1808a0f421e7c045079d0f5602283d487a701141e943d7808a0f5a1b3c6d706cd0da636b836886d71b5c1b5436d8dae0db22b7c5490add1bc636886f08ddf1b4437746ed8da21bb2375c6d10dd531863648c608fff010c3ff45698bfe15a26d1c6d524a5368602a92149b3f01148a147b38f66174238ac7150029367606980a11b33028c2f74d9387f215341db86869b031a1c08d8d5e9afb179c13e827b0d0e35de25484ab0065357e2f385e5015247fa6aecf8520ca0e74814457b8c3a15ea67cc6750d7933462918a2e98c31b343658bb8984b18b42a585a524c922464488c1580ae137a5eec54f0bce08bc1514997884a122c23b498d85ae155a4b1d08b073a3ec2483c6a30d4a2e72402c3511009232e2948527169122861a881410675224626f84db076e0fda426c5290a462d4a41bc43b01a202a2415c16702ca1b0240ec62d100f10bc2414805869e021a3ffc06f004608ba3f9cebd1be211ac75c47b79c6e434423590c88f37014c02a833e8f2b18b494244458d9211123c6d2591055192636486488f0b20e441b921e8f071a2c2fc874d8d924632371c68b0dbb17e4221c6c90db9085e2a5821680d33f3475282fd20c900d603480450ad219cc363803507b61b8c3a6403580d21b1c01a80450ad219cc3c192330f0a238c1c2844313451e161c48cf88f0700d42f38043007e1b1c03482a305961a3c36480450ad201041c18c2719260bf41d08793105a20ac3c286dd073e17e44654777885245123b7c03f00860a9a01ac069008a15a433980350ede1b1c1ed86e28eeb17e434592228dc70e2436488a1112217e434586e28edf0f6c3a6c8af24660e4c4284731a2820e8a393c75502f51b7e36486de873f09c48ab42178b4a4a5201ac0690d9201142b48035073e1b1c10b88cb07121c9a10bc1f500d217e434786c9007e010c1c485590dba20a44158839105a1e0c3c983a505960a8c10b826d22ae233a1cfc673248601142b4839f134515d614085ee806b01a436480450ad219cc01a857513460e2439386c711951c9e31280450ad209c416e835b0f121e3440a879b0eea210c90f89970b4a4a5410b870384620b2c1604575a4660e4c43c45578c5a195a10bc5a50c52194a01ac069042e0e7c1c485f90a861a3c3648041007e00d402180450c6e15647a78fdd1d0636ac36e815701ca20c44158815105a1fcc3c9855d0b1e103496282cb07420d0c2ce87ff100220843f087330e5602b40028066873f19cc03486c7073e48cc2ab439f870601a410b86c7088617e42a1868f0d920e7c2c792b4873f18ac328421780d219cc1cf82168a83128429684fa842f48cc2fc868f0d9215d42a082170b4a26d446783890dc7189413886498dba16fe8e19262842f011410b83890b7d085e91982168b7f437c2aa90c48b2b20543db4575a46617e434785410aae15661c492228aaf238c1c284428a830bb413b91de896714b437a439f80d217e434786c907060e7c2d285410d8e12cc4674541870601a42fc868f0ce6488c3639243088717e434786c90966238a1cfc0690886155496282cb070617e4020868f0d920e7c76544b384e2) (ReplayFast.packedGroup 6 0x3e9424a93ad05b20904132826704be09647bb8fb31e9e3d5c101804d043a056473b81c7038a0a9a10ec03b0e460f743b08d9b043a03042c88afaa75b03e407a93ab9b364da470653a9843a164411b53a7a48a3a6c80287010bc6174c7b49059037e4e8e82c81c10549401680293a1a0b64e7e29b904aa00b07e40fb863727420b64042824104ce097c12c93a30a6e447c7f09005007601348538291273e377c06b802b01120fdc05691010e664e962038c3ca74707e40fb911d2016124c24a804d07ba42dc1488de8a74303e407a939f223a37a472d849109264da29cfc4c10a6e14d46ef8e4d2232444c04580ad0e661cbc3a8929d01921484238910109ae3c4c404936d1d7e06bc79e539d810a0b629cdc5f527331a3c221539785ca0cda8f1c14923c648a29cac5d90bda0a829c9c60f0d3f1a7c3785391849a00ec025815323754e3e0ad8101098e04da230c61108c14e3608b8686a717082c117431784c600b482f83172713158c11753878246003405653858c124e0e34c856aa7030ca4343537f86661a1a39bc75f0e6d4df639980aca6f715941e95379820604929bbc0a101ad4dd63a793738e8a04929b8c75f0e954da60459368a6df182c2f782870ad54c960919325026d4da606493690e794db6082817d026e1d443ac536b8ac20f4a9b4d28f015d4d9e04680ad02fa1d5439740d5813203c406a46f7a27e45dc37b53658f261e448ac913f0ded4d8e341833aa6c31b3c9af87e10f1220fc37b535f8cca19b49aed1eb26b7456c1ad53598872144a89dcd77267613640a2913aa6af097c1175323a44a4c8a9aac0fb23254d4e0a89345020a1cfc3a8813697ef03b40718bf6a6a3129c26d50a1894212745bb4f7da156428429b8f7c8e771cec1cf534fa566156a9a6c66906b54d2e672853319b14d260828134a68f038406f8f5ea68b024c0644e0381da038c70153438ea204d29a0c62504e2192299fc40f1a594cf607a927d104d167e39287690b3d4cee6bb84daa67309c41624e81882a3a0299bc20304354cd63478a7ea5174a2c5cc5333808a00fc22e5331a46e45ac29f53038dae4c0a997c27706d54cb624e84baa65718c4994c23d0b194c9e09193258e8a1d3a991c6310bdd4c8617e8d90a63f1ec43d3531d849e46ea98dc5fb25c94c6639a8748a62f01ec16c5315884e113a3e9d1bb0fa51f3e3e784ec8fa71f4c27653138c1e0ddc37653118bfa1b82987c11102954c361a68a92a6170d3497e530984ee0dd41b35307956a122c5524707871e1c1a982c60f0dd94c0e1768686a5e31a6c9784d1d8c4a3472980c63107e6161a97fc625246d4bf617291aea5f71f7497cc83325ef1a3436f52f58d3e1bb2979c2ef047d4bc61a686c0a5df170c22152ed85ca0d3418d52eb8d421a1a974c0e501654b9e24f84faa5cb0f142af52e3845a0c82970c22d17b94b4e1b992d2a5bf097c16c52dda44a17ba864c6a121914b6e22191e50df14b6621792558c6249522e5c5cb09f14b5e04c8032a5ab08b42b552d385ce0da2968c58f0b114b3e34786de8b7b16f422152cd987a1cfa266c49d09994b2e2f682a4a593128424f8b6aa58f03dc22e52c58b8a1bd2961c22d0fdd4b061f78032a57f0b9c18e514b86ea452a95ec2990bdd4aee11692b98c1615ba95ac60907a54ab63468fc5238a39e2955c5c108854a7e2199242a537183c1c086f0a52b127425b52918d4a139437c916b0a7949d613b8366a4e310cc28b8510a4df0b9c34352658d1a139436f878d0a792c9e5938498a4c7146c378526184460a8292dc49f23bd49661ec84d8a4ab0fcc23e52538c6219dc1f985870d5e1362919c68d0d4a1394919853ca4a30ecc1e752458c5e1c02921c6110182117a8a9d15309f217042e3923b8886479437a52358d2a4a828efc68d0db6454c27c883b23bd48ce3f287e30e3644fc90ac4430b761bd28fed13f09f2477e2e386f4a3af1f7427d51d3a3ca110a8e8c7c91065470e1d783f4a37f3f142458f879f0e20ca8ded25f06b946de2fd84e50d2212748c7c3c5096e11243d687c6a31b18bc20b841f0b0d462e3eb84f8a30f181c34e86eaa30b209c24051838c120f348a7516d903620ea819c6072065459e1e290dea2af027c0694f6d8d2e3db28a8c48b2239453613485b8a29709dc1b651498db649828a1c37306d945062f1836aa273132c3e587d8a26b092461e513385ba0d72898c96320b53a8e2fd8ea2a1bf3acc73c50c9845a0c6a861c83b0fae39e236dc7d70e361b6a85ec02b01a542ee1e284e5093a1a4425b50778202419e09b8d430e3140ce34e914e9ff710bc23e4fe5884e1fc27eec48b21fd3f6e2ad8fd9896e3f4e3e487f49f9f14643754fc58bfa110a7dec60d0a2a1baa7dad1c50dbd202e245880a9f0f1c7429d4f6d8c1a3d2628d86ea9d97109c27c4eb984ce16e275ac42909f13ace25b8eb18f4a1f62756c5fd24453a9e253850a9d470f142ad4e9b8c661c023dac7b50f96132a741c0f501b111fe2f0847e9d030ebc1fc4e7d8fba13e273cc42722890f7601b83dc9cd71b5493848038d96200a6cec62723a1347636591be97bb1b5c8c548398d92461a416c6c922cd209e0288d9c904b15245ee48238a8a4a6a36dc6c90db5208636a9134903f1a9c92842c98c4a0b2240cc0572299205636b9138902714bc8b6480b8c3e)))) (q (q (ReplayFast.packedGroup 6 0xbdc0918749237601340258c95065e30b2a3ac0f10132034aa39c0e528e30234056546f8a92153c9ab546d98220bf46414cdb99ae14e466d546b849e092463f5469807a00ec64254678822103467e5465840649e2a31c0e501da2f82a30cc3d0e461ccc9c3c745270d517e22b83d4a8bb00e401e8c12a8a703d416c4cd38a96339c6548ce319a618eca29545b862250d2a2cc09901ad31cea2b8c6b18e614cc6335457a8ae347c29a8d28a8af14e429b8d3aa8ab1d4c09b545388d215dc5ad4cb39a4618ec659542b80e650aaa1ac5490a9e50d2a28c55518bd513e0a881368f3b1e743a9544d809e012c618544b819e120aa24c5490a9e098c1174fdb8bf60f147ed544789260f1467e54458a3e510e25084faa8830b5c32b543f8a9215341e9514d8a92152c8a68eb9286550f63b48724a87715242a58b7f171216445c2543983ba0ce2640cc810aaa32f2a1bcc6f198a0e74659419b847e0cea0cbc19b032e47faa1ac261045d50ce63d8ccd073a32daa18cd171a76131c61c542f84b208faa16c5490a96020c04085b8a85701f407d80f7104950a63868dd0a84f0e0c384542587021a74378418d8322063401954238c661c2296ac6a125a950860538117034150662938ac88f9f1f3c09b433380960ccc6fe48a386462276305914e86670ccc34d804d1c3a0cbc7158333009e39146e28df5113a39446cf86990d5e390419188a31cb922766e28df5009a38741978e2b0666227425a94191c8122760268e1d113a0bf4709869906455066199804f1b3e3912605c3af07a5228e70982fd0aaa228a199c04d1c3a013c7228c0b2832135c20b805306660cbc35f85831b25507e21c8482a83b18b416c541b9c4e0e747155419809a387419786c09b8b05846e2541785723fb21b3c2ed06710bce179827b06cd505630483cb0add504e30882a6a82303e422e540f8d5a1a1a1e4c60307921172925c1930a2e492aa06c05300a207caa05c19d2416067413e836ea4171a14905427d8bda09ec13e8820a81312842805407871e1c22a02c3c50ab5477e24f852f23bd500e219850aa80300b411753138d2e4c4a9ffc6290b4a19429fec7410eb5454e35284a122a5196e28087dd108236da32cc65b0ba6196240fc545103d4fee0b1814aa7f3110c9fbd1c51d694fd63ea8eb4a7e73d7c7c483971edd482e289843f24154fc625384d8a7df0fcc26c44b38d4a12ca8d0c54b23414fb611f8336a7d747ac2e4835aa7d30bb41b352b78b424ada9f3d251079e0ebc26c53e59a6a1f6a2adc55b08924f8e3d787f4a7c310741eb5361870e4d829efc5a30d854f7675a93db8fba20cc370482387be208a9ecd28307414f5e36993d585ca1a1a3f5c7eb101d4f4e89f91eaa7a30bac096831ca79f0aa4152822304f200ca961c27725854f361a68e9ca79705ac27953c9832649c62539270a5ab182c96a53c78726052a9e2c5b7006a021a089c113022a4cee3578686827b00b4013813d26754f0e17e821aa78304540898686a77f077406953bda7561c62093c4b50202049a9ddc5d30bc21172231c58d0b71116e23185d908b54ee6179827b06d94ed611293b38c1615aa8cfc3d3079e18248cf53ab9a8604d29d4c03701d21c629d1c5db0bda117a57ac31102611216350856e88ff11fc2424963809e012c786476b8c5e1c2210ecaf50ed63ec410e905b223a258c829c539224d087610e9005810a01fc31b82d8843b2bd43b5821d1f6218dc88e8539224e258c829905a92c7401435d89628ed70b3c3b55041a08211c4713476b8ed6124457a821d0c6e4e8a3b5caf5043a18dc3b5849327474e8c7d2904b0a6a444c829d31709e51dae57a821d0c6e1dac82985370a6a444c9d493a380fe02149d153a989e6020403d93a385b2412a829cf6901f23e942998fa905b23ece042808109e51dae57a876b03f2125c7d2476b95ea414c3b58fb327554c5e04093169f671dac29b8ddf26d239323b5caf50ed63d5e6cd85371bbd1dae07a863705b2096412f826704822bd4059873327463ecc7a78f570ec61dac10193a8a74703d431b82d90102021410e85370a6a13cc889505395ea4e7c7b44af595ea03ec07b87010bc6174c16793a295eb1c042f087051d36087431b905302de07fc0ed81df03c24ecc57a8e4d276a0b3c82c82d9010a13ca9dacf3d01263c4c0df81bb1bbe3afc0a793b50a4a4ede290936ca76b03740648d898e7a4a3c0564af5a766124424b849315ea06fc0e08e31276a4da46c453b5a68a024c39e928f015e372257ac493092e124472b8f171e82024c06481050e7a1d5c0be92430a3e2bd29d9d11d1e86396c248849709264d14049873d251e02bc6f481bf2255414e31b93b3059e414a9d9c2d904ca099c362529f8a2e4a7a9d8c633100d4ebe2e985e108bd414e82d90530a66412a9d6c10326cd4e9e0de82a2a00b447440bc63b225d087616787051d36491431b9005274e087406d849705b23e9404081ff03c2393406e8ddf037e446210ec4c11d361c149229005274e4eb41c187010c26087424985f70c821e663cc8816a75b18dc248911d1f4a148407d82d9010209940ff907f03b607840ef8f3d1c9a3c4c049815326d9087631b93a7248a3a6c80287010bc6174c10e8faf0e0a03ec16c8081072607fa10ec637043a03ec0e081bf05b2097c153421d8c6e) (ReplayFast.packedGroup 6 0x84143411380ca00840899021050f0a7ca4f411382263a1c02d80ff0552019481181f9037e3d6a032ce87233236b43588e871b5a019418b8441022603fc02d872907fe00bc14394b8862f044c07f81250e921cd46548cab015e02347938119022e0c5c99d9020862f03fc02d82a9a90e407a032c1131d0e016c01780652042056c25a901b083a0f3c220901f01d2103c1ee411380961f3c776406580ca3eec7438ca919560aa40898eec8553016c07f814f0d76403417e81230e961e041a3429f883e1582093c29f0bb60aa2032ce8700ca3bb4093802f195232ac9bd83172035049e74380651dda46643e783c71eb6049c02d80ff26e5532607494c5a71e36b28ccc15b02b2408435d900c8f9f00bc027804d203a3fb40a384190b060fe21e3d01f0a7240840328eed195232ac0894317896a044c8104127824e0a1c80d4065824e406c03282878812407a0b9c2870bdd0196032901d1d0e053c025803900b605cc1e380db0e32350c18b43c7829e012c01c805b0032466418b8753078e46ea18bc0ff026905ce032901d024e406c743814f009604cc02d80ff0032408425a83170f9e46640b993738e524dcc9c7c1bf20454dce3588dac8f9f12d40a7804b00b603fc06d8728862f053c025805b01fe1ca400c80db233205b418b46b181d2407a032c0650802049c80d40659d0e053c01c806520421ac43cec4c920491ac620f804b00b603fc0108019026e1d4c8dd80db010e0f1e0b783179eb603b480f4127805e4dea032c02d005e53149c7874f0e8a053c1e381270aa20bdc117405b80b6403412a9027049a3eec6548cab062e016c80682471fda09040168065047d158e89e8134878f12d41d6938f0f3a0f1a032c05b201a09347dd8255204e00b412080650b4608ba2b0c16f28d9019602d82eb235d018e178868680bf13b49b987d080b7009c0108019005a00bc6548cab05e2016c7dd8243049e3fb4813805f0b060c1c6bb86b10d0d017e02d8fbb049e409c17885631dda019403180ff195232ac80e86b10d76417c8108e87098e1f3c9c784b50e9e406c947805f005e32a4655841d07a60f3c2b084410d0e0464793902308ae52c46d654c7883a0f4aa62d37b20350c1e20c83f880b732ac65482f100b61a1c0168241060e1a6411754c3838a0a9202dc1191e4e016ca5ed4bd2041530644e822ea97b1ae4814405b80c6158c77680ff026a1d3c947902300b64e267ad8539203d016e02d81bf1b59158e1208ca91956158c806832f1fda0924121902727123eea2b1d4bd195232ac123824d04aa3fb47dd90270ac64f02a5fc6b3278152f66548cab0d364f029c4c115005a4f041839388a97712d4a5cc3cf20354bae17292eaa96f0ebc20a83cea96b106c27954b38376408aa40c0e9290152c604680aea95f100c1f054ad82de51e607981fea6eb053c9ba9478a957037422394a988da4da2987c1d7261d529e20d8086a94b022c06e80c8a9474f040a554a186621a1a6eec70f1bb9527e35d86b51ab9527620b83f4a93704240f4814aa9330c94343488f84c64662446c88f111a021a9d2c04f27490c4e00c8021010d0c1e18983070d0d4e1e9479386a92f0ec41e8549588ae0f3aa49c307045d52461d78e8107ea523e3188588a6f3055c9bc548d8aca0f42a45c46d01914dee20e937aa91311ac064472980721ca2a43c03902b6103c394548383ce455aa40c447015d51063029440a8ff059c987546d807e03dc0435467870a0e7a9c9c37d2725511e1d983d4a7eb11e423d85ee8e6f02c439b9336a50f040c17e81228ac7158c1914767809a101c2bb87250ece08da8c0c031005a0f4c041813099eb01fc03e83d319e700c41174cd380fe4602665c2430406087a65dc26904c215aa64ac23f0052035a641d1a7047d30b6654839d1975304604f91fe9157179ca4047ff869a50d2110d47f0c1e19d41c086ed0e161c442f3876f0de215242a6851b07aa1ffc11082a728de097c98581af062204b4a298d5f114b014c02a9362913f127c9fa489780d60b62110c5490a9a0f543ff85e70ede1a043418675036602dc0e2828d22960c846168221112e47fc08d8c110d720cb40a1889f13960e1c4ee489f99ea14d467948978a9215341ea889f114a22aca2388969823014c8ff8683066e050c1ca42218d0615242a683d50bce1dbc340805523fe03fc08d832f1822088435a94568443055c09187490e961d943c08c83044209341a34221999632041278220985b0a342f3876f0d021a0c62186b7185a01541979466988751b465d4c2d851a4a1a3ffc5e70ede17742f286810d0615242a78675054a0a840d980b7038a310c6169435289208bc3ff86c3010a02048ff84f30236135c23e8c9519a6335a616c6830cea0c741a086b7185951fe307867507021bc42f3947f037e0a94a3f80fb0c1e0e0433a86f10dda1c44a4185e7037e0a9c11482d8a90b44fc37c54838bce06fca40c2a728de0a92a3fc38118b551f622380e9016551ee0a79479820204d2a3bc68303c2077419f546b8f8a1f6aa33c11b23fd5176a338d07081234b2063d46b018e3242943d45d19ce320c6088ccf192a335ca35946702ae1554026820301da4a1a621c5e70ede1a0434185490cea015419191ff063a0cbc08d4c2da8ba339c6548cbb18863044667825301d650d40ab8103081a)) (q (ReplayFast.packedGroup 6 0x38c9a34e0381de380a2bdc6a30af520260a788088af31a8c2bc433380920cca605c415181551660789458a9b30e4ca1154d7883650fa95dc6a12575470e20a91c28ce7175c3394dc3882a370aa6ad199014e0682a69c2cf0e1953461c793e8a6e70bac9b9526da41249b40c5836ca99f146ca12470d870a4f64a3346ef87021c3437754cd87021bbaa65d267106a1b7aa64c1fd03f6021aa0ad17706b50c86350822d0fde505413c827500660bac0968320a98b10cc28b850ea5eb0df497a54bfa96e161a989c711262552f69358360a97745a437e54b98b76170c9ae54b38cba1b7aa57c5af25a949de1329276843f0f3c10f83d2a94f012c0aa8c3ca6ef03d46ccc0d726ee3662a4fc58307ed522e2b2822ea913181432a548781ea455a9dbd28f1fd94eae01283d2a71f174c2f182a0a71b029c05285eea6eb1104a5b4dcb9b9608fa9b9c2e900654dae316842f0c0617ba0cfc19f00654d4e2fe842708914ad63878dd0a4df1b5c937502785d20bac91250218a361a7a80ed14b2346063c0c591fea037180c40e900d81ea209a7ddc42508913c9e8fb86409ddb0b3c31f4563a68a04142b1400da53a350c064800d02693a1e30d82c49c9f210c91b4cab844a084a654d2b508bd1ff64188d350abd1e7633c8338817702ec3bec2790151166e727910f08d6440a2b8c6290b0d0f1e314865482e704049ba4113879e52dc1d8847c803332a465580191dda044c1e39020822f0a6c0b94113a04a14cc80f405ba51e52c200ccca9195600640a7815302aa3a1c806829f204100669a9900d0032044c810805b01fe32a4655811704c61abc7dd905f1d0e0bf41a393ab0ef9045e08b84c10032021401790270f3a4cec12b8fbb2036045c260811320424d4c813879d003200bc042933b04ae4074030936b1e4e3eec1fc8571201a016c6548cab0b361ff43a2937320be4a1c7435373a6a6044c81081330cee19e4355811b296635729b5cca9195646643559028a03b409c80e8411203d407600c802f010a045c260879d2676095c7dd803b07f215c4813804b00b61c943b4859b203715442aa83d320351e7608b879d20394d4e08994bca6770fd4a4783f8a33304649c641138226045a7f6c08b01ba02ba08bd01f022e053c0a981551d0e40348108cab19520a7a10fc6090ad5045e10f8e87022e52cc7ad4dad875a52ba189c469295d087e01c804b0032016c017933b0eca0c4c14391bb20361044813825d04c609a47f68fbb201a080c17e821f0aa2531a189c0e91b5a045c9c78f5a822f012c02d802f02a246647938119022e042c7438039203e03b41899076a6771d4c4045199a03e012c0a880ff289e1d4c3a7928f0032021402d802f01da408c143901b292a36b4a3683ce850f00f420491ba8033006480f40658126037c0a893b726a500661438f5b00ca0424776810b1e4e043c086805b005e0c4c8cc8dad26d600f480d933b01e2521c010801902d6529a99dc065050e3d6c07681091dda05440858f2701fe387c9b9901d0ac64cea9b9d36b007a406c0178415079e4dac01e901b00b601940858f2702123bb41438f5b005e04340878313233236b422b9022a6d700bc032810d021e0c4c1438f5b01da0424776815102163c9c025805b01fe1c6494e8d43026e13049b5901d26e6387c9a2846507ea105ca43c53920414dce03281091dda0a1c7ad8151009600bc086810f062603b402d871926d640740858f27233236b4010801901e24dcc810816b2713105c0435373850e14e47ad536b80ca042477680ff050e3d6c0a88d430f3a04da99dc09329110c4e1ff84110626409a8ccc03701da054402587230f9f4a3ca394313995232ac204901b26d61a1a14fc6b320bd0a1ea598065a03e1f3c99d8163053e40847439373096a406c032804f0092407470f841501e60c4a032ce870f9e0444793933b053e40849b9919900ca409c20982870072016c0178723251e4e2403f80f7297636b4a36c44129614e2674380270f9e0444793933b053e40849b984b52036408c1438065204e104c02d919900721c6494e81630042006404381bf082a36b480e808d29124efc70f53738f9e4cec0b1919900ca409c14f902108260a1c743805b01fe008400c8729024a013c02480050e92407470f873501e6021c20a901b2902531299dc29f271240828ccd01f01da03a4a628f5a8f9f3bb414f902102264e24a628eed00ca409c14f9021050e104c02d80ff203e012c9d487819a8604da358c441015d0a7e80f829f0d611d2e96693448d633d6c29b9024878f40a418bc6ab27810a7e1438065204e3a1c02d8021003205bc80f8411053e3bb40258317203a0f1ca3680871b5a036c07993a91c3e4a74235808b01910f1e20d901b299200e402d93a50e66408c0df81a91b5a3c9c0469480862f0a7c776804b00ca409c80f841102de0a1c02d80210032105ca3680871b5a036c07993a91c3e4a74045948b20490a7e0b7829f203a105c154c4d709e50a7e0888f2700ca409c80f816f050e3a1c01c805b00420064017829f2036106ca3680871b5a036c04693a50e6602bc22083ce853f013c0888f27082200e402d938f1b5a031604680e9018a5202143ce87029e056c0ac8eed204240346548cab297d044e262902480cb0194743802f02260a1c81084b52036408c20e9494850f) (q (ReplayFast.packedGroup 6 0x582ea8b951187960eea0c8c191087e144a2bec61d0af94aae3eb871b25565442b04c2dd04e20d82b03cdc50395118628b8460ac0b471497356038be61f82b00c3d50841325612c8c94abff0bb4afec1932295553e177954eabf706240c055f9aa42511c28955f7ab5620f2afac5ed087a10fc3b78032abe714649c9430986121a1aabbc3932aed57c628581b50a251cc6398921eaa13064c28c9508a9fb064c8af416182c253f2a5fc38926bd4b9631492e4a40f481c73c52e58b4252fc8a74fd38bf63f4c97255ef8fba39e2af6c52f0eed172e95087d70b9557ae31686548b9b1b2c2e655e986f248c240dc6cf22b2206a9f5c52d24b54d7e31291ea8ce3185c2fa94de8b9b173433892a124ce20f49f545cd8b9a4d7aaf3d4cb073d579620e943eabc70a9c1038c82a10f3ebc843839d20b157860e08ceaabbf10cc28b8ea6a73b01fc9ce55dd87261c12aedc373249544de0c9913686df0e440ce836e9037563440d55d98b421952aebc18929895756217845caba710bc92155d186f60b9c13b901d0fde088c93655cf87261c22ae6c633280d4c9e080814f264d572e1de92baab930ddc93a55c782de07faae2c2e5025e0d2c18e55c38c5e161aa8ec2cf2a39570620d83d6a2ff45fc7dd55bf8f8e12daaddc2cf2b7556f624585210faa39e2addc61b0c8156e602280430add56de1c88de2ab6b14843bb5167893e459aad9c393029207c2ad8c2e52b2956be219845eab5b20bcad5c7a5096d05a60b48130ab53051c255811a8f3719f4340936a83330bb41c6950303321e6c0ca91fea3ab09dc1ba91d514611a8696a864f0d414b4e0c392d2ab4f1a34ad2c6df2b4720a4ad0d17728cd567e175959d8bca1a1aacdd52702ea5352accc69b05ce35f48a142eb85d20baaacbc6310b0d56561bd90c8ab274dcc34355918d1a1b24ac7c49d2a8d56362e6866d06b5562e0998231067d562634d834d0d85561e8169010ab0b19dc361514385ce450aac1c411187956061e28fbaaaff0674a81557d872a0ce2abdc4250fc155e631387e0aaef0624939555fa68a0574aaf557580aa015c2c655738bda0a8aab8c085047d55be41786deaadb1d3c3ab817aaad7109c2265553832653a2816d553205955a6740847caacf081c11f5565872e0e747c65327a64e04d2ab1c1030245558601c803d0979542e1c7950aaabf104496655478a8a551aaaec4390a1d1dee3e4877aaab712347dd55258d2217dca928ea28c730f143488543084e17dc69a87ad0fc23a8c31c8448aab308b4976c69b25d9555e151843126f5555608e84baaaa70e647b15551870a09c41af53e38ff2207a8d9d3e3262932ee25386868d430dec35092bb25aa08b497190c91976107409380bd2365553e1788032aa9b13fc2e7835eaa970f4c22d50218c1a40827e9cfd309791fae3f5863ca97b52f4a935549870a4062aa3c6a725414b468e087c5058218fc11892d0a7b309c416793d906b553be17494eeaa8b18bc2c45543a9a6276aaa0c41b079d53be13a94eeaa7f17642f682a6aa7b010c01f8126817302fc05c80d2aa77120c21187e0a5d74aec96a92eb076610741e755398bee17cc5955537885e117aa9ac02f034154ce8cc81a0a5c71a84971519b8c06466aa98c425089d54be0d582a6aa5b088c153552b859e2902984c2ed261148fe30c923eaa5309f4905836caa13143428786850bda0db28b2c6a122c90dbea84836eaa471a441e295232a4f127ca934e3f9a6a1eb471f5527884e13faa92c7eb0c7d548e9f2855eaa430ec41ea551f88360f4aa8ec61b0c7d4596304914f22ca15aaa8dc3b1079d54660b58130aa2f015c1f88032aa2b1784289510387be440aa89c591179146162f185e70bda4612a88c49f09fd543e1dc84b0aa1b050c019550ba7d254262f18708aa0f061ca815165844e4592a82c7f90af9540e176838d06dd462e25984a10a5a462c41d55018e422032a7fc6050cad1c0e31486550e063812930c27524c153f6084814aa9f717e4345855ca41b10cc28742eb8d0a0bac90685129ddb186c77654f9a9e60634a7bc50d0a1e12bc21f8032a9eb08f410954f3895a10f428544618866030423054f1886647c2a77c223042553b634085eea9d7061ca74c2e722955346302827705411c1e38385e329a1505641485c92829539e2538b9aa9cb10641fa524f859e493aa09c6210b223bb23f4c60508721fa29abc61128264d5c15254e38bf617cc58554e18312144aa6fd1d323d553769cc925f073d5356176914aa78b16d49e253238a964c8aa67c5e929a9017e0ad805e8e6f090c39b476784921d9a44bc06f112d4f7629093dca6df15249b752918a4e4a426bec6d71af9364e02b8d9286430dec19054a981ca52a294ac68d25293bb62fa8eec80c7368403154198a46506209ec07502794d7e2e2935ea1bf127c86f51678d22459a412c5d510491bbe30086eea50f0564943549181ce02ba975c54925d54f0e20a9490992b03d464a536981ba4da2961c24d2785151e1b992c2840b151c102472b8a8e1caaa4fc609299d526e20c949ea917098ca45502186fe408205dc4350175524e1309492a92b0584a4d548d883a5232a15c41b29294cde1219336a84b1754a1543c988620f22303c607284922ae2ea88aa95eb05a457a54db869a4e5a40fc61f103d4ade2ff92b6a68f) (ReplayFast.packedGroup 6 0x149c3528ac1093a1a3492d84e515ae50a43e18829096e3f141de8461154550a63d88aeb02762b34861c6a50a4e44fc7a4c6250de923460c49358900f12442fa853b0f1a110a3d8cae90f624ad457347b18da604ec56685f5043a1ec41c186ff059e2344559969f106220a48e087c5247256ec2498aa3085e201c06181e71d0e09b42e787f115ae1844a76935891a317d424896988f6317d4382942315661244b4d413b91a22ba409d96930f622bac29490c309c63d2456b85151546109424591550fce165423983d923993d2686184e3158204ec4688ae90f622bac34b95b52b7a48e455187e30c1a58f457387111e91430e560813b11a22ba43d88aeb0a52430c2538ad72b6a1f744209259871238da861cac10276234457487b115d614a434b969329ce2b5c21495b524b21f6c2ca814909ba0f64239849121854966560813b11a22ba43d88aeb0a525a4c21495b50fb616540a484dd07b211cc245851b1545430e57386010e221baa468c13b21862a8c4688aeb24b220a491c913f1026577c56b5259a5ee2b02861d0c30276484c56b84a70a52122c21285fd2d262b04372868d106246fc2ca84e324b211ca3d8d4290f6155b6291925aa1872bac468d2b50f61096e291920682772accb4994d915d6096c1c1813b15462b048ba8ad70a46430c91b413b95665364575825b07060524b4984c111a2458456b8523246e20ec3eb8ac1093e4b9c78a84f9020a10b4ab6813a91a32acc560969d29b22bac12d83832d26234428b8ad6a3c70b3c1d248d18a4648dc36d883a84b7052446788d104b6478c91483ed05e20bbcb4a425b8292233c468968f04b608e48f3868505e213841f69695806603440c281f2ad1f23444678149047e0bbcb4a84df2d4213bcb4756a182920bbc19c8171119e23440f880cf09de021ab4ec51b15d15a560a4833911a2233c1f3968f03e2033c402568f82920ce40b6968e95bf05bc043841708fd1ec6b4a942315662b9c56f8aa30bee1094a118ab309221c242f096932b7620343d8962515ad1ec63d886cd0a4243446938477056e1c8256fd69d0be617d456f949f15d15a76a118ab32d425a7457456a18922145456b95bb101e1f5cada8ac0ad3b508c559969d105248e456095b515ae145cb0c569b8e162ba4b4cd6a12b755a565739693059e5a540f3969b1546087437f870b100e2ba42fa9698ad43203c38d969e900f12444038ab2ad372b9cb4d969715d15a6e2fb82cf09265a66320880f0e365a72b4acae7059e0e0c3699693119e234410e86ff2d2a2a8cb4c8ae90bea49c456b969b2d3e20c441791c10f8a1e94add84911566120c23e80c301a207a40f08e8704da18449fa85490d061a0463991ff15be138c08d868b1582047424f84baad3f17d4b4ec6e515815a6e2fa8423085e2acc29084910c82203c3eb871b09f21984221569995ce5a5e385821cad2b2b9c10e82cf2d2617dc2498641101e1ea438d96971b52108cb4a569795ce124c2fb8ad7084e5a5622483bd2d2a1c2c57456958dc64e6c56f92bb14995a4eb49861b15cd5a4e3129691a56a2baab47c1fd010d51961219464a83b0a7c098500d81ea4034a0e80d8ad1b106c022805101ea49dab45c39b20e144de75183c52365205640a8519226d5a2609881caad0f00543ad817aa49318b49245685894214ac75a56838b1e53eea7d92b30dc55a063e287888e530404394567fa5aa2e628cdc6d52335454e2919152827b01b409e55d98bfe5762b1dc6a52c7559f636a9630a6371a4498d457d8d4615f2b39c6032ba906662f381989d471a4475155398bea54e2a7ac2ef29e9524e1059492902b14641bc819306da19e4b398814acf7014423f53bd809a4ef2b3bc5fb2ced59e630794cc899f013c02584ce9727127c24e8b92acef0f147dd56758f5a3eea8bfc42522fd3eee2458fbaace7176437856718fca14eab37c619092218f23d9c4250f6559b6049936cacd70ef42c79032acd348e4ada5325829e4c92b33c18903d54c960809324accb09c41ad523f8bee48fa8ded1bd0dbd598e2918b74acc3148c5da565f8b1e52221e8c3af07a1597606780fcacb718b424056598cd63b2ab2bc4910c81595624985f70c81594e30b863caca309b415255d98c52576296ec62d25b9593e3b683e2aaf717f4abd564d8a8617ecb25c6cf0c4a09c43f0522fa45e1e1ab24d13f2c892be6248849315f1591e2498a52ac8b14a471b56438a463b2a8aac52922a959061f984e0ac7f487c597563d8a52124429d563b8c4614c437e46538bb21784329563984fe0a3c2f745a7821654621f5c5a70c520fac2c3563793c24c044f5560b9aee4824b058032ac6b52e4a6f563384e21112b18c54b197558be31485a10b0d58a60109628ac5b18143294445888a0d6a917c77906010dae1b585e3245d58ae2fa8442ac5301b409852638c1a498aa82c3ed07751f36a8287cca5df456438d92ef06b5589e1389616aa134a3c0594ea786f2542228ac4330a2a3a9ab12c1891b51588e2a091690965172e36686f5107a172c41d5621981611629aec38b0c4a09c49ae561f894e4c0a34fc37f0d3d587695087d909f1586e25d8eb109f1586638485e11d4d585e31384250e4155e62149578ac2b178c15254038a2e500ab09c5ff229d584630282a2ac1f1a14aa7843d0a25583641787a50975))))) (q (q (q (ReplayFast.packedGroup 6 0x15c02888b9092611fc45e85212de614ea28ac06d00e213cc46088df119a590428a88c8ac83230446f88cd0a465b9c342851b00aa014c89586b90675233645c805309c659c44648523119a1f943f196f30fae44fc45e8ecb24ae126cb20813a919b015c02891551199230602b805311822324b7884a709c1121e02b80512dd64ad409d88d7090e22f42489671118a14941ef90feace3129cb7344878872121a460c05700a259c445c88c10a46148447388bd2c5f18ccb7648c180ae014446088cd88fe22f2460c05709c65bcc29d849111ae4ad447392110bf22334b1788c0ade710a402b80530fca1f5c75a87f109361384462567180ae0144271847f117a148424596f32ce15bd692b813aade71f5c38d8ecb0cc23f12460c13b0d4655b446056f180e201b427956ef8c5a015c02896ed885e1202b75c62f2ae95ba631685d90ca15b8e20b847ca9ef53cc8bd94f68f330b3c3cc95baad3316942c3488f8086223aa8ac5270a462e3a8bac697260525e68ba951512f25b8cb4c56e780a6015c27056e5926a24cc01956e3948614a4a7e8a0cac3f494cb0f5699aa2a25e45218527144525e68ba951512f2270c0ce89bf2d3125e68ba819d2dc65034a05852712f2457c2948932adc70e348bad51515de149c2948acf13da45d455a56e185de1a1aa8ad51507265b7e4f688851106064cb4cc3752a515456a8a96992dbe064caa34f898a663e22b6fd6df0a4a288ab6fd42314195a664f69515ad320dbc2539423159e149455a436f833a0dbc3429514adbb11b49b4538980ae4e228a8c52922a1593e292848b221d551e6d485e10e11424e8498e9f096a42a2163c4a12a8d019eb278066857f0b1c2e482be8c93189432456db866e079419d44878c66121ab3ed6c12cfa36a421f960eac07487c901857a888b0b743478444a3bb1a9c8ee55938d361b542f2843f2b25567636a959d0a25567e34d86d5094e567c6d445cd893a1a942e65235893e48d290bc43b01a2121a41cc5432c0519b62a185f9242e1b8a228c66b0cbe19943368838889711442e0844aadb3519cb40951ca6b74864959931a8c931924b6c866326b55b668f5865d0c914bd630092f4a9cb1f7442087df24ce5ada1dac58d0b120ed4a7256d785ba0e7c347922eac6b13dc3f051dd8c3e477204dc09b006532ee36a8cbaa97319bc3338661282b0e1ca5c9635282a110ab6ac69b0086010418f56d393ce147c4f256d18a6e4332b67c669088901663a3871700b2048a8bfc54322fd51960269464aa2b545438447b38a8617ec3d98996ac4f1b3cb1356cd8ba611f29a7c5f9269e1b8ab64d6c908b15b2e2fc96a0ad93072422e56bdad7a3a8a916c61b259a012491656c784da540ab62d03b0aaa3f0ab61c3d92b855b06a7391cd082e2062556c5290a4e2ab294ac3c52432474494a56bf8a522abab5ed2b324315aee316847ca3fb48e48fe54bbab6a45a4a5d56b987da11f2b5bc38726995ad631296b3871248daac5d1e5246d1b962fc86e4a65b1394996532b81860b2c99c4147ac820fcc92a932b028e48929a6d2370df217249a644d1ab161342b58c6e3105e1e9441887ad093e0f1495693530a6612da8bfc3c50bf645fa05cc42f0c5a207423e80b9181659cab55c49d2d555abe24f83c509795ab62978e36ad57139425b517f891645fab54c427093e17ec1e286cb0a8649fc73c91670fb61f6469a87ad0fc21e94751844f0892187425e824f082203a40ad9292a3670f148d9931aad4f1d943bf56a5826608c43e6c7cd09a15a7e2f983c52d3e4862685c5f3078a109c73c84931a154fae35293eaad47185c91b56a1893e4fe2916c271059e1b8c91682c48f1b1244372878d22e114060ba8500ad3f47ecaad5605ac0a1b92966c2cf0c361b242f98543070a09c43718831105220d48e087c50fc245dc38f91e1267256eca8e955107420e9412480e308ce16649a2815d25995a7624f852127f14b06318823d090611f406892c0ad335a64384569baa2a573ab4cc1892a295a5e2fa86e4a38b549c8e29218ad2b0fb427047278e4e1d0ab49c38723d6479497b54bb8c4614bc37a45418a5a52ec2a046ef88521bbab48c8310f8a3bb2b47cae322ce2a9aa99c5af0cb146de2458425236d50f63158acca52750f42ce527f9cf24f9498d51f78a2e45824f5c63308f904ee09d89ea9b6f11f4575c41707f12b5e167923e959b17fc9494ac18c0a49fa559d38d2a651ec68fb95ba8ddf188c8c5413b9b6e2acc3d886ef02762b34a148aeb158253b456b4ac18f622b047e7c6010e221a5c7e754ed884e2b9e312918a958336dc55987b102762b345738ac10fc644fcb474ac18dde2b9c2498db715661ec409d8acd1582139429d852729d95a3e57494ed95d650a63858e9a9f7b122c29291709b6f1bbc245813b159a14943d88ac109ca14ec3f1913f1b6e2bac551c70b22391bbe3778aa315ce04ec566913f15d22bacb4b87b095d3149c352924695471bbc89f92390f622a8c09d8acd0d2e1c447de8ad70fe2171c25996908ddf1bbc5514107820e0b7c526c42b085a5a1a377c13b159a2b04272849d0fc61f0c3d8860d149a12dc1de851b15d22b5c28f853b08b2108c21787f115661f74248884115ce36dc3778aea95d31ec428d860d08661162526c7b10d2a408452647b182762b3457487b115d6) (ReplayFast.packedGroup 6 0x175415182cb11ce2694578870d152d239e05a834d07820bec2ee85e50d0217542a586bb1342014c0288057116226e4473848109ba519c4a0898527c61e224d2c0b50baa179c3ff82fb07820a9c151943b17de32440638ce30d7234fc4d2815f02b631dc0dc8c22934b0f0469f8d2d081e03a4652804d006e02d41a0946507ba1a3c2fe94389347179c2ea82d7054526861a886b727890b1e1ba85e7016a17543ff82a6816b26841638c2d016a0724a1b40b5816a0b1c4c1c5e70baa0a8a163c3c105f626941ba868305f602d4148943b066e0e0c66d85e50d02152c8b183952daa271445789b511c60524364868f073e0b74af889830f0e0b1c4c849a18a96153c4d0942f13452696673864f19d1268e4d08cdb114a17742f285e70d06175419b81df13460e543b7901c9347336c0ef81a729aa0e524d0c0b5134217542f382a0934302d44d041e584ba08fa05ac67503ca1b0ca2480b506f619d4ae240b585f619d40f286c10d86193c2da944900862294341837b063a04b405a41e58086229417d85dd0baa268c32a946f051607924d1c043114a17742ea86750b6a16dc35a94410cae021c4158cda9343179c2ea93a687830f0417d86750b1e268c36188a50bba175432a8cdb02ce268463f8c8129ae2692640c04304be49ea4d2c5dd0baa163c17d86550c6e152c2a7942f1902163ca2e8cdb0d060cdc62d89a498ff152c2a684d707f1316e07d97149343163c4d186750d8617742ea82fb0caa336c0b383c10c6e152c2a7807900fe02141ff84ef0836105c4d0942f2e2a316c4d28c8098b7152c2a7942f19b62294341867528de0a2c146831d02120584a4a96db1abd269612a946918b605744d2804d18fe322c64380ed0aee4a4a63fc555040633f467d80ed0ecd269663f8555192d2686341854b0a9e4fb21e0c6750b1e268c36183c10d0615242a5854f284a02142778b7f17324fb42ee85d50b1e0bec32a8cdb02660b2c2a58549177a1a9c4d289a10c6e0e0c97b8cc1105e20d43e5871f099a543629b83a4a84b268c2a482fb0cea163c36185dd0baa195466d8167284951462a5854f285d33062c78cc11a460954a6b945d19ae070463381f903ee167aa12c2d505ae4a028b1c8a50d060b541488da12a1a0cda05ad1ff0baa15349e780b522c5268e2c785d505f6177432a82cb06820f0417d85e50a921754a128045006a268c35c86e3266620d44b489190e3e0f141d48cff0a7233f2181c3030dc550961a682cb06821524a288a8d0e1a5092a28c2fb0782163c67186b9068217e434594398596110c41a871f28ae0ea2a12cae5033228e2671c5dd0baa19421e0c58f05f617742ea83c10ca1336e2a5854f285e4d8a1e0c2fb0b1e0f0454b89c9138a0dec0f24c5ba8a231420f2d589069a19d4341854b0a9e0c7418d816b18b6097c146970105ae08fc0848087066e13bca4a81e502c1316e3418675063a30b4a1c93d1036e068c6af43c18b1e179c2ea82f70782338c1a0943506a21ae415089c50596316c93481990e1a2bc262dccdb18b5338ea1282f728de310ca898cd718b614dc671551385ee06dc455542585f645362ee85d50ca90f062a482f70cea163c341854f07821b0c8a6822f06460214040833b09e60524522514da29a27144e482fb284a543414881c92e2154362f386830baa0a8ca1d82d506760e54b83814303d2357a8a6c2f705f61a0c2a4833706464534a1dc5e70baa0a8c16a8da0a29b1a0c19c89c51392153c2a68a45016e54321e0c54917861534a12914d0392030459c83d507822e2aa12c9c5033229128a6c2f7286a0d042f385d515e25bfc151488faa262f0a231c263111e107c2314d418a9e1534b874cf985ba0c0217dd709229a0bec35d8d411a6614cc6aa42fba29a356467c96fd0a961524b7c8bbd0b2e0d3454689a713461ffc649824f09c608845e1939b0d1e20bc3d29425100a13bc5cc943b093a564417d84baa84b15244d280db284a31ec69981f709260f7405e8bf0adf31ffc649855529ae34228a6c6830cea5c2ca1697132e121b04b7c841f066e0cec8a6971583be07fa6c0c6810d0619ec33a81df03b63602b89c5490a9601fc03e85b8ae2306f4a1b56a7868e5a9c99b570f831a368aa1cc16f01e61a0c0ff81e128715c3628f8bac996f18ec65b570b8cea0884b8541e583ca357ab85c7130d7d5c1e341854b0a9e08fc19b96db07295c062f385d50a96153cb834c2d985a316a659ccb31a915bf64df96fd15de270c2ee85e50d06175480e56fd8d0619d4b7e97092e025be436083370676107c8a681df14855c261108712ae0f320c9b157018cea1afab7ed6fd069a5c02b82cc8f0aaa3402b81c5e50a9217542a6845f07a95c0654a83412dff0b2c38656fdadf61ffc4e189bf0d02179c34185d50a9e153415181b1016e070c019811b0286290ab7dc34d0bce1754a1a82a09823044460856f98a92152c33a825d0d825bde20f85b89f970bf47e552038bea48422bed257240615f2b79cfaf223214dc89556ed9f5e448c29c9118acf7416486d839b1f5d59061679058ac5f061c551c38d1bd9237eaa7868691af16d42db8086919b4454729846b220923067268471220122e602b967a8a2b4474885846b1cb5121e02b805109c6230446f851511ce4ad424388d7119222e4b1788bd0922148455148b991ae)) (q (ReplayFast.packedGroup 6 0x39c66d8cb080c301841d68bdf13422f442ee85e50d02152c2a683c109b6105c1fb848313422f442ee81e1194a2f621e0c5dd0bca1a0c33d854b0a9a19d41fe8d93090602146d0947680c326845e88bef17d60eb45ef8bcf13422f4403080db0d020f04ae384da87832f340808011077a1a0c33d854b0cea364c20b83c117ca131402f43ad979e2fe45f584c9179a040400883ad168611a45f04bf993422f445f7c1bb17cd2686a3189a101da0a4466b4b4380ba01845a1813697b70eb41f04b438ea61e8c1f049a181d603b465848e781ca4de498c94b081ab101c8dd40118022535c06a488d81ea520a06ad45701a9016e02d87228e6f1ac4197944c8d63013c0268c988217009c0a180d281ff31fc68940d5802203fc358810b01aa06dcb8140d5808a17742f2854918165c0c648847d01a9042e07f801129ae1ac408581a9037e06ec473943f0106021420a89a101e6014402285dd0bce153c2a68c5f03fe00cc0f081dd106e51343848bfd1b422d0c6508c2f1a5234ec61c8d51183e092401b80e902b641da358c0ff17b630140e08bf88217579400840ff97b600442a4854d17ea531c07f41098a92152c5f740ff98ee3114628824f0076319c208888d29ae31ac07f8c55190e03bc0848763294e30a41978c53266e0bdc6e24109821630fc3998c6f0a921534a2f83d517a21104046949081ff153463380ff01d22f442a4945f18dd03fe6228c5128a2314c44694d718d6042c63b8c670822093c01d8051008a153c2a686b117a2026401980ff021230a40aa93bc8d63314c0268c3f18ee319c2088c51049e00ec2a4854d011a1cdc391928f0d620f5239bcc3f011a314ca6b8c6b02aa30a461a84411b8a0bdc39b488d98ee319c2088c0d192e2f440748cad111a05640ad8c572d1a31aa446cc4518a25144629804d18ee093c01d80450a921534391928f182230fc44694b09823514462980510a9e153404f8c11006630a407f93bc995b325c6228982992f01442a6854f008a026401980f10d021a0ca2c80d3192e269408d4c978bba17942a581452ad1321e33a84e30d8531166438c7718ce15242a68261286a516c17b8c0d29ae31ac0ad8c4528be00e42088bd101d24e1c6458da118a531162f28c449923153c2a68051013200cc340868303ba076408d4c5f80a21a0434181ff1922077408d48e791ce368a5edc0110a96317c2328dc317b532460ff89a58306269262fc01118be030461a4c5f98be30d2643d4d7190b19d43614729829e1ca263fcd37098e30da62fd4d708824da46174c45a48630d62a4854d07a930c66ac8cb71a6530be5f28be10a662faa5a1c0b50d02152c6e184e125522d0a5edcbdb1a5211ac68b4c138d164d3a5fed43117fa130c2628c3097fb34442648c348223058c987409b80a6044404d4bdb88da11c46864765882e31fa26ec68100a6015c26e476180a24b5a008c0111a01042e028810a863b088428e401199fa340c0088c130a6e06ec62f41e3a51e51c2008c011192232f408e8251049a32b46118c848023324465e8159002230bc080831d17b61d840918ce703c51d866488cbd05fa321414b8cce863b0044617810119fa324465e81590a9203a40f1812305ee0bf4642832326c5078e080804b19fa324465e81590072152c2a687430e92350c8dd83ff080633ec1fc84c1026d004667e8c91197a056401c8c870eca1d2467f81e317fa01243918761063a321417e81230022086a04dc54f0a9a00fc04d431d992232f40ac81e317fa1d943a4811d0d0619d464b82f7063a048c0818ced1889325e648811d184632b42a483230566325a0f1ccfd19fe1d943a48c8700a6324465e8159007215240f18cad1a1232140218c11188a040c09182f7064651246678c971a0e0a5c6458bdb251e338a684c7650e9233f467f8c87192232f40ac803905fa048c003801124f1078e6488cbd023a308c6429287188a078ca434cff81b6038c07480ed17fa2f6c62f8099277d1d96673803919fa321c6488cbd02b246ec00480050eca1cd408e8d01258602b46428bdb184606fc0e48c2c990f0ffc2078403190e33fa2adc5fb0ab5338e07394709923324462f8cfd0a7233fc35c8d0899233244673928f1a3e338c5ed4d1fa8e231140d48d00936b040c4da4ced836a3402673ccfd01d203b45ed8c5f19c706f46674cc189822022648cc91065a33b42ee8ca58e120e2405a4c918e9e51ec6174c8b809a09243914c8798fe33ea611c6830cea0a2c18e946e97df099c32785b8936b055c09149a5830a47fa085c0410a9e153404f810b0065268eb4186549343268420984111a3d268699f8d3e91cf15242a6851707a9223622083d48ffb17e434587fd0dc51ffe2f285d52d910f065ed8be5096a2f3217dcd591a12155464942c78bce175415342698bba175432b419983c2464a05ac2210332272416380b505f617742ea82690d6e268407c865684d30b1c1e082fb0bba17543ff8ce683330b1c17d85dd0baa066413487ff85221952134c3c119cd0666163803f016a0bec2ee85d50ffe066435b865705f616d41a8826901f222323ffc7ff016a09a416380ab007e0f0417d85e50d0215241a885b5039206c406080bd0a222014940899312da24742fc91368fff0b1c3ff80f911cd1ffeb7d80b4858f0bec05a82c70ffe0d344d183410bce) (q (ReplayFast.packedGroup 6 0x585c64d8cef182e322419582fd197d215e2f6845c8fd31fa401ac03500ea26fc381807300ee0b6401a86eb138a4e6c414917728ce304447148518d1e579a3f4d4d90dd6222431987030fd22144a6c85f529ba501c42b48518c66509a3f4c07529b2220a3b7c2fd1e8d1c0e4288035115e536403a88a90dd622b42fa8899092256ec407871b2d2e226a03ac03500ea1c0c457448585ba48bca3340758dd600d403a8485138901d60228569006a01d4039803f00ee01e43478703250225a42fc876f1232180cb39893d2d3a2644219845c8edf00d403b807500e601e40228569250217e405a868f088620c441487ad22ee519c47196772d6224f43f489908e071bac242c70f09091bae0398077070254f436382d8860759dc8e495b48237046c71d8e3d08d238e214dc60f0dd500d60398077006a0b64181829a891f17cc1c48625249e47d490f429b8e0600d4039804300ee0a6c16c848f1f850a6e14d8035059e26ea381c29b006a26ec167848f053600d44dd80730082010c022807705b20e2474883db115a0bf41d0899b0f2e267c3e285f32d8a2fba247c0350de61c4a1acc2dd26b900d61ac829b0d8e54f430280350ede193c247827711b5123e363829b091e09c41c5862505360b74a33935d0f121a8c8e0870313611b1e30086970d8d0d66312829b07020e241ac83db115a0b741cf935d24ce1a94351884312fe26c491b8c250a5224da1acc29b06b11b1e38886ec86070e04a9e429b860618dc14d86c705360c0c2fa8649117e2174219842f118e30e445d485d8536184499946c780e600fc02180770c2209dc16c82a285370e24363829b2c5e217214dc3db06060a6c41d871b24324e6c44d429b8d8e0c0c2fa86170d965a8c8f6921f0cca1a94430894310d625bc433829a90d709dcabf886a90cf48644188427238a1f840ba96c690c31b1c17683032c5e219c43e886110e6484c5e893010b1e168cb5e887890c3152c36b961f2c62218434c969f10f122d62fa86488d8f0c0c2fa86490d8e0e2418188bf243220a489f88310f8a1a342fa922323da04ec35288c3059e3bb491f858f260222ea363c3030bea22d4324c38b0c9115f63528c3e8607256c1ed857d123e0c0c2fe844310521b1c467491f8d1e226a479c6a50a4e48ea181c57d0606256c4798389008a247c2fc856912a1247e44d868f123e474c9af491f807e0114b3986a3123e2554a6e92110a9618a445f94f11291240e3149698890b181401a4303808601144ad8605090a311448183890d1617e41818371268222d2622c043008a181401f837b2a7e1172324c2710c91256e2be895a987f149c37a4c398d1a14bcb50457d8afa1b1c97b8829119f44fc1c4921f0c4a52fc91b86a5119e30d613886f6919f233c4618c250a5222ea363c6050d8d30be35194be8afb15f4414917707b622a461488d32c5e220a614c38b073d15f690c86e30af9307e301845c98230dd4a9e4999a3ca58aa2bec9990afa242a606ce731d7a14e47604c0182920cf25fcc83f0f8a594a181c041008654f418c82cb06820c0a5fac71125e92fbe30b863e8b0b18042c24beb8a465394b21499b808601144cd4be58d225aa25f0c231042d1ca6025872897bf012c8334bd99bd643ec223911e97a358bc4304bcf8cce491a5e6c54325452d0e2fa86e093833d347d185551f2526ae0da915e8f1b17d43c6499b8d324ae24b1c6110545235629291028f1b14943c6484b87be473a413c6911fb5161638894cc8afb182434c95b888f71a6c1728cba87a301540298685067d0a6e439852d10d5065614d8d85032a013477489630c22181430585851e320f442be8f11168624321e8c1950c1618444b183d11e163c444b1804d1dd20654302860b0b0a3c64308829b1b0a2d0c223890c853706540268ee912c63c44308829b0c0a182c77185851e322d0c23d899a8b0b097420c85830b7115f620a8f11088e3c2a23dc5551e160b2620a83d0832b01246fd819501e63b7407a8ef5009a3ba4164832b06cf0e7477d42c9809237ec0ca80f31dba03d477a839b1e0d06560248dfb009a3ba44b18047187630e45e7847b08f24fd47888827041a2f442be858307e63c644d58b4313821614425897b2582021c35282c911aa0e341b3819502da07b22c2c04d1dd2258c61d80491bf62f3c2be858308f6161432a49c192c601246fd8c3b009a3ba45e78f110afa160c78c8b43187211ec41393f529b227045e6865496872d0c31d8ef493570134774823b0afb258c0268ee9187601246fd8bcf18724fd4106847b104e3c44027823f04b20974a6c8ef50caa3c6431d89ab0afa27025e8c08507d208fa5e7c0d7005600a405080a3236255c41fb4b438c6e013477480491bf60964a294585809a3ba44b18c3b18722d0c2c28bcd85023c0a5a1c2931e0516169fa8c950b0a4dda3b0d2c326e24a1a1e0d25723ca1b920d2c5fb2809046e08d90eb08d6438a08dc47108da4382030c0611342046c0db81c518dd046e030811b034a26843b08b42823701844d086810d06046c1e08b430d021a0c08d8061037e2f341e081bf18092f360718d2296872fd40718c668ec3018401f80db0d021a0c02883c1023626948ab43c1807e153c2a68760875b12d40b9406180c203a40738cb101ba3004a2889a118ce036c34183ad03320cfa1d6c06101d2) (ReplayFast.packedGroup 6 0x200c4ba496f8a8e26bc8108905006e00ec8c4899512de254a43dc2e725c11ff624f95608a8f212401d803d0072151c48289530d1a1ff44ca8321114e4bdc41787a50ef2558433783048a8f151c49685fd10f61eb44188d3e9a5b17e437192b31a7521ee01b803d2a61151e01b803d10f624142fe85471a5a261a2a3c953087221ec48285fd0a8e26a4316803b007a00e43468443106220bc69a87a50ef2157c25e89950cde0c14453847d296e4aea43dc87b12a61a3424f95610f4a55ba69dc03b007a1a2c2af45478a8e24144a9921910621eb42a38905006e00f4249844a8a8f34ec4a9854710f74a7c4c34547893e55848e8803d00761ff44ca8d41120a18dc43d813b2c561a3c2a388a69a8318dc43d813b0bea00dc01e8427089e1e9c3d6923910623f14330868f09fe229c0ba94e89a7f110c69dc68d12a521ee43d89a89a5b109c37091fb089d21ee2fa887b29b219244d949a58d4e0f7c30f852b085212843da8472802f005c4d24d29802e360268fc0171a81235e00b88d69a2f005cacf4d13802e564a688c0172991343600b938891bf005c46f4d09802e59f2683c01729ed051e00b814695bf005c56f4815802e2052681c01725b9340600b960a99ff005ca944cfd802e553a67dc01722f533be00b960e99db005cacc4ce7802e576a671c0172ba1335e00b9516999f005c8b24cbf802e502a65ec01729f10bae00b82ea996f005c9364cb1802e409a190c017064132b600b9372994b005c93b4ca1802e492a13ec01704f9063600b818c832f005c0cb4c9b802e4f3a64cc0172415325e00b93229923005c89d4c8d802e35da644c0171af9209600b8824990f005c6af4c7f802e4812402c017100931de00b92969003005c4004c6b802e39aa633c0172449317e00b920898af005c8ff4821802e2082629c017233900ce00b8032810f005c04345418c4a15020d1c1a318a531566d89045088e40da629c1a726150e46369868686d7061c1c8836a98a3543c2588c45876e11f261fc5c30b92562c2214c39895a129c1fe4c17ab1658aa608c6230d4a149437a916b1f792ffe317823e80b300e402c4bdb870a48b25e8c6912d61271636692348cdb1b2433649bf807651924ddc5fb2b0126c634896ca8a831a942a049a38d1a5a82489c68d2d39242e2f58912833f17cc48540a5814a067a1f0c04f07c1267e3478cf8833303cc0cc43b58bc20ed24cdc54f2dc12646217944a92ff1a44b57496f8bf646ca4b4c68d2555256e2fd952292ab149c91948ad829e22b24a8c40117b50dbe1c8836e929312a4a82494385e256a249ec69b2b8924de34d92be92671a6c937491f8d364f4248cc69b27ad0c6e34d831a832b012c0ca46a18bfe1a82489c5db2309242e30a924e91d718b480d48e3a87e467a46dc6c92af5234e2ec95f4919f1b34abc48c78bfe4b9231cc6cd0c71230eab2902c917f1794a6748bb8bee556a457c017083e099c94b48ad8202048a454c3b3298d226e223857e801f053c08084c9001e515244cc71b22b20b749cc85c306b5222635294148de31a5c37848838ad2270a43ec4c70b3521e6786846b1e211d8673c93e51d4509eeb4b91e515d1067e00b827b033d080e1018760807f005c02b83f5244a00fa18fc69b063d21ce04980df0e864a743aa93450a4205f2435c6ad2781219e079919290c3005c8dc923c8f4714a42908a3087c3101c03b405b806e016a007c7410f46032400783e090bb00dc074872486230984188940115e91fa6204803d01da0574391470381ca03b46ef46eb867a4bcc19c457f81ca52c225fc4090822439225cc039006e35aa1edc605054a049c2f1821513450ae61558f91072e3dda155c39d2d1501e60aa8153210101de01d931c80eb12fc33084b880e71e2c93387dd106a13fc022c5c10dc1010e00b808724ee099c35f40418bfe16bc9c1403f87ea4cec1fc857f090500d6a17833a803b174c2f182a6802f0f6c3758017006a005c00e87e911d601d448585f50e064e6c41887c5092256ea01ac913003b01cc03b807505b200fc02180450c22215c151401bad224e6a00bc7e9002e01d4499861b0dd624dc2fe870327360b3c41887c50926190200bc2ab00820e0c00d807300f21fa401a801701ae00fc00e80450ed60fdc08d84471aca11a46b0401b870600d43f4801b003a01dc03c846d08d60ae43b5823f07ee3ff2020c04100ea1bac4dd85fd0e065374469807300ea01dc16c8c10855701d43758041137617f4381868f0d92189c03987e9006a005c06b807705562ffc7e28831105255ecb1382d911a638841c782ad1c690aae02080750dd626ec2fe87030d1e1b2444182ab056a0adc42e96170e99217603a807300ee0b6465742ab80ea1bac4dd85fd006a1c0ca6e95b711a5010603987e9006a005c06b86eb00861234155804119123234708888908ea0e4c7e844758bee0ad415b923f2c2e2032020c07508ea01cc020807705b20b3c74544758e0601d4039807705fa11d416c82cf201d11d623a80750dd601cc03b82d9059e266c825899f0d6e1554824447580ea01cc022807705b20b3c81a42ab8bee1c0c364868f088612342fb8627084a01cc3f48035002e035c381801b00ee20c441485950f8a190431e858f10ba11d45ff83d92c2e570c155823f1c31217624685f70082010c15a82af0566)))) (q (q (ReplayFast.packedGroup 6 0x2e13a8caa80130ecc1e9400580160024003800500b24df24b4c0dd28e124fe01b80e7237524be07494b090ff146494d4147894e051a2e2c5c70b8a5872436c10502f921a602a8207197920de2a486990d0d1e46113852323ad1aa6b1794d50d460e240c98a2b14321e4451e83790d511e463518a1902ea25a4373c83b057d1aa634b926313f617fe11385232bdd16a630593828b1b0b9418d454782d652d2225c38b0df10f6e2d1835d8d321afa164c66f06b90afe29192fe847704cc26642278a46210497f413f8592511cae084d88257198cb15403f8a4200fc095862f248a573ca03813f13c2218c42f870b141e02c43878a0c827f18bcae7851f12de04fca148a24827f147c31795cf12de501c4f2886910da4914058870f144504ae01f852102563a6c3878633280e04eca6c887f0a8e28ec0589429147904ae2a38a0b125e573cb1795dd0c5604ec5ad80b10e162d72058c38508a100fe01f851f0a462e7c51f852116be02c45e4962f02760e144288a9105ca1a6c4db844b08a22f1c0a4834d067604ac2ff8041044e372a095cbbd0c5a2e145e88b331ff6302c0609672816300fc28f8523173e28fc2908b5f01622f1c06dc3810d8d02c6167861b2c5e04ec1c28271029226e40398a9128ce1c343c49177068247043c891e11d0e08c4061833b0d0a13841f683a519fa07d40c281ea80e70b941a6837f06760c6c031c2572acd00fe2908523007e4aa450880630d2e148c29092a9142201cc06d8b63059e186c03186d12c5e2ae41c28149128202d405887710f26203c8f083a5074208c40fa8537068207ac320833b233206142f985f705de2d646808b0081b7018c067c6010e224ffa039c5230a424aa45088063018601cc06b80f5019e2d8c31486010e22195a067c5210a462844b178ab9070a09c406740738186148c29092a91422018cb178ab9070a09c405a80a3014201cc5b180cf859e3a1c3b880b1a2b2186c1c282710a42148c1cf958d14d6554429085230d9a13dc8a390210bee2c02039c6d10c5218042f74063ac5e2ae41c28149127e250449d8b6510a211445358b6307d60d2c03981751a2207ac031808706f624f2039d55124ce01cc41a86610dbd018e1c2885114d624fc49d845116c6516407a95d916b20dec1ed403f8a46148428f82bf016225bc58d8ba3092617dcadd880f0f5255ac055842708920ef4167861b144e018c1f783e90c6255d4366803f047604aa01fcb1b1746124c2fb95bb101e1ea4ab580ab084e11241de91590fae289c05a86cd01b6033c09f80fb090617a42f6843b19fa163438986970d0e126c27f81752a0607bc0f58ad3066a050ca33803f29de29f22c6ce4d056f52940458d88827f033c5d185f7092656ec40782cf0c3604fc65a8e27228e09c415b8ad3071a40c209fcba3059e1c4c307813f054a1ba462a413f819e17b4241412b85b2412c62a8caf0e261ba48a386e72ca102c629180b512de147c15f8ba30c36289c03183ef07d218c4aba91ad13220b3c11d808705b2053409f83510c22468c569838501621c4c36891a104ea09e467e8033067604ac1188a7d23c22a84a3340b18c22110451386312aea32e477b91a1027209d413c874f00664a3c0c18f2d02f202c40608db4847708ec2d68588857f25bc15f8a268b0744f4a5242bf857e160a1a5c23b0b523812095c34b06fa04ac8d745838c621694a4442c384f202dc0c28836857f0afc161447984ce096470242c38c0a4ffa15fc2cb016a25bc161806307d218c4aba864f0c9a381424182310476030c067808723462b4c1c28583057e2e943b886d122b217bca338281127a29f2161c06307d218c4aba84790b4a381411e823b18ce050c0c18d1103d504661d29283073d018eacb85a50c623fec4b78ba31636124c08c95970c62163412e93292aea11fc067847d0bd2319c03182c30b56021a161cba3262e0b3c354904a823313d423f896f0c62565c2c682310b1e030c628847d023217b4217950316362b4c13885a51746124c167861b058647cc321496f8c6255d490e823d028e323421d9254828f18c4aba814686e30dc4a74827705ce4b8c305822d2a5d114622882710d9217d430d82cf0dc220c4414883523821f143f091770e3e3a1c16095bb2a3a55441d283a101c6119c124955e8b070e1410b82310b06195416582bf0ee21c6c44c86e32cfe29f24a9c5ff0b5e195222bc037007600f401c8e7f1ada115c73d492d9f764c7c40547fd8d1a1ff48e8962a905b0e1c8f5883b22b21c6c36f86631059241601b80391bce3b140e190b2914f0e149ec487b869a56c2424d05f2a31200e2b28f4e8ef70d0436245478ef6112c4c38547135e14643d5c60f0de11dee2a38381135d112e3d5813b0896229c16e803b0072254c24f86952ac21dec182444b8a8e26bc01b803d20420dfc48288030896124c36389a89007151c4d78953093e408448287a7247256d4b21892d285226ca3d5c547135e0de43078953100640849c987ab120a21ec2fd89949007151c4d7827706f200dc01e8039114e200c48280c10a36527c6b98dd323024d5a401c547135e254c24f86952ac21f1c3d68037007a109c22785f7262626a23d5c547135e0de44b78037007a40844828427089e1e9c91c87ab0f4a21243fe95270cbe05d48a186c70e1633b413689a91366) (ReplayFast.packedGroup 6 0xc4c69585390d7234f2189c5350a6e1ae469042ff85520bfc664853719850bfe15482ff062614dc19a8cd9039206d429b8be30da61b44623808d28e6040c399872f0e8e1d544da817b02fa148c28f83990e4b21445d2431385fe0aa40ab8039015e2f5c63e8d2b01da14e469e8d47082e33940e481b517da3134189873309e61ad40b38d53032a3b02189c89b125e4dd468242ff855202bc26083131a5614e469e8d4709ae30ec672810102ae07240da8bed189a023409b936d264a1d3c17f928f0e8a226c49790df02490c4e26086d50da214d429b83351a42135c6198dd30e9e4a3c66c81c9036a2f8c623851d01ca51b2154c0af17ae31f46348c6d18e20aa418980e917a6072462e43ab9ab23542154c417029a0eac1548c2a8757054c35c8c588627105c63a83131856135c0b384f286270c4c20b8c6907561c9420886b518f11c96025859d181e07140d784f317a6310426093a9020a1e022cec04b00721c646a18cc109e50eae025831318d21b5436986d102d6303c01c86b509e2147463c92a7088210442328c1d164d02be5eb8c07015e31c419ac5371a4902be2f485df08fa301c5f4867d0daa1b4c5af84e117ae31f40578c691a1e1e7c49d87250ed20cd42ce825507551da607280df17c65164601472582ba167635c8cc2866b013c36986d10e4a1da438986b50d7218dc6978cc30b3a0e642bb8cf1066a327249dc039006e30640e28be28f3f101c1d5c6b51a5d02be5f485e90bbe11f436a86d3180e2d7c2608bd718fa14dc632846912762fdc18980af0d7231640ac8c0f038e3172189c6b50d7231e412a8c58815f11a4201804f0a6e4644391871918964a3c3cf8493015e0c4c6d68bd3075650ac6314bf797ee03a4a2c8bd29897100c02786d50da23f44593493b8daa1b4c49285231275301e5f485e90bbe11f45eb8c7d0daa1b4c3688c751a5634640768d471ea61ae4664815d0d6a161c6a982550a3a11046048c07183b18dc3894c09807200dc61081c517d9301e201804f0e4a2c9c3b4846b0b3a30242bb8c9519452fa62f485df08fa2f5c33e84d9254e31d469585391a792f5e5eb8f110daa1b4c2f485df180e14cc5af8c1d02de2fa260ecd3903823372603cbd7180e2fec69e8f451a8d301e6a386d50bd2175c368851d037e11725fdc16f29692fa6b7184f297af353c7a38f4f1e221b4c2f485d70da21c4c62992690c9e07740eb8bd719c206f40dc845f1f86351c60e8d4b17d2301c62584d70d7203a4046846d019234546638e110e7d2f5e78886d50da207040df8ce517ae2fecb6e8fd188821472629c6d10da61c4c6298f4f0cfa5b9c78885e90bbe175c7a9865509b2169446b8dc3258e3f0e36a86d10a3a351c2998d389f7b06dc1524f538da6177c2eb86d10e261ad432a4f478cfa138426d84172dce1b4c2ef85d70da2353c38986b50caa0b5463b4c538bd2177c23e83e709063d3c7a3867f18a5353eaf08d4e9e9f19f40b1816f09b53d1e2f485df28f2120a629c1e101e6479c62992289e8b07049a54f119a4a070466c40c588120312785c5d50bca1172636cc750a6631b239ec1e30e793c1e0748719187a4a7439994a5091602ba77dc04f009a3d4a771cee31df6094c1228ff49df73b8c7f5824920293b8e123825504a23fc276ec1671a193b0612a95829b43404c83e863b2111364624f87909b1b1354a50400f88e2003a6bdcda11e8535ae6c68d6b1af636446c5814f048e0bf4b534afd95fa2c2cada8b209d63100c234800e9c5336ec714907d20f241cc74a84011c3311c470c4eada232379c22390f685371c2c34b829b0e161a5c0e093049d53145423684691c893a4620483c507b939fe1ce905c8b971b3c138861b2a0256ea2e2c5c50b95208e30f88229cf7128489c96848c7b17dc3e287ad089259ac31e4e738e1e50f240fd65f103d39ae62f91f09c7b1a3c7564e3b8a92182c2f743098d360c2271cc6cd0926109c320880f0fae59648a34e1981ba003a708c255007205649d24e058a3a12c4a8781c5076611723b6c03928c10006025800d0192000438c47398eda1ce22c0c2070b02015420e85652c72317ca4b4dd38202513a02fc4c70202017a6dec16f09e5222616e868f111104661c281189b4f1394574852722e5368e7ea906b05fa3aa26d0cf3d0a6e3c8a6c4ce091eaa0acc7af4d8795a6147c56e4d8181ea021a6becd751b7a0bf46d34d7780a6015419e4d7380aa09740434d6589aa0cea6b0c4e32b55357e8b996a29ab3148c2938a769aa32a1c28f8a7c9a831a4434a8a8c9a7f414c88e4d3b8d221572689ceb11cf134069838cb98926124454c4cb59e5a3cf431d8f4494432884518851f144d28862938523144132be7cc8d9b29563832655c5370a6a444a62ac3bd00e9314629496a28ef7163c3bd4bc7973e28442928a26973f14a42938a0496bf4aa49524b5b8a52148c503459f8aaa10342cf4aa1884e59324dcc5c10cc213e24dbc69b069a1afa1afc27107160d7a3fdc2dd06b51fd621e8d128ebb0b941a6831e8b9b127c21383c5263649fc2e687f50a661ebc22445cd878a3f6498d42378d2a0b742e640138aee16743fd879f0eba0f8c009823693673c4c2238d86935f35e42238ebe9353366c7cc84471f4926662fe93db1fc926564cc8ae8930f1874416497585ba2f3202cc5a12c25)) (q (ReplayFast.packedGroup 6 0xaa47d98cd30da618dc002861108ba10cc1bd8cd6800b1aac38487e90d6a05347d9870b19a61b4c31b837b10920fec16c870b0e121e640e6851d09ea1ae44da837b0d6a0aa43558cd31cc628cc60c95f1095a0364a0f8123000e0e4c0698089000a0e7474a8ef91b763cbc0809366800b354c6258e8b1b5e35bc0028598800f001c1ce85371b41001e62582ff0096001c6bf93671d990bfe249853707ba36ca091cc19180e46940918d95275a3c82091c9b51aa6328c682804b0202327461e87490e66048c3b78c6928fa331a06cc393293a0bfc61580d91c32269644d839d1c510bfe60c8c0705fe27044da8d051a962be4025876f18d23a44663479986ea0dec1c18fb319a618dc27181f51b7a05bc0e0918d03fe398416c8e171cc6143c4d243fb9aa60dd41bd82a92a721c241c18fb30da60a1418483231986551421c850307f6073463c81f518a61e6266bccc305b2398a661c309298200b4a874575852615d2632c6371a320e146804a339986335c7dc824f202916668dd8c3d0ea61ccca3d80ad1b050c261848cc88b2f230c69f907a88a333c47cf414d9f661c2c35586b90d6a334c369863717f6151c20d8ed109e61104308806d029a059c76b85a9043e302c015802f006210c4ae18e6b05b208fc7718c790e120e0c1bd8c1908fa035c6cc8c6508a2165c24a90491c960acc80145978b2e166451944519a5e0f746b589db08a2272a6b5cd7d0a6e0b3c6b74c65983231e47718d6b1b1231941ee4ed78da60a1422981cc9da3106cae083cf0b520ec41424ce182ce3b4253cc07d199127064e08f9b19c23e8476b84c914f13b961b287088e531ca47bd4d4f9a9e3dea70ccc4b208e3a2c7108daf207a38647784edfa6164e2c191833a9db3097c9c58323066d0a5614182950bdd3b562ea85e705493b4636994a29cff39fc7bd4ecfab9e052a74ccf5b0c763dea749c5d925953a262e99614936b2fa44da43fb882e0fea142c28525791fa60b387e89b331bfc3698d9903d539d6308845e9cdb39b41cb839d1f1d39b681783991ec92ef62a18545177912066338480855b0ab43204d638c7642c24d2cd63134a17d43cc4e6998be490a6b1c7991c2217d46b14e638bb255ca730c08500e22b7c0f094229c4f0e4c3754e178c6e352c6808e11859e0462704cd4f27e5380e16795489983055c6604d4f9a9e4172660c15d198134fe69f95869bf3055c0ae8e949bef082c19b4c09a7e637dc6044d3f8c7634fa6fbc39d073641a26dfc7a112a136e617e907a9b5b07346c5c291039d35b60a48d2499c335b47364bed99c22fb23b7ce670ede3d626c0cfa11c1211c47cd4d6f9d16403c17e8fbe9adb3dbc17e8f4c934b29a45478a85134a29ea6b1c13b15a22adc4d28ada9ab7013c02680491c2d354e01c803d006e35ba664d4c1271633226a8c183044a00ca69cc3851971306660c8d389a9f0e648464781809e1e024dac9b51cbe054c7344d4b8922591a69fc39b073a41ba17fcd39234a0bfc6034cc399ae330a69ec04d00963b4260cc0eb183134e660c80ef01ce3652697c039007600dc6b64d25805654d2690c47f082e339225fc403097d31c6638824d04aa3f9a68cc49313be273442889fe9a2b09441228f509a1f5164a6c94749a0b3b4c31d8ede99e33d8c31d8fac993b054c14393911e9531d60258c748e53327482e42ff85fe1ca2672c63307f3120c23f843707f131e60258c788c8703ac3214c07980e39b2670c39d07363a4a66ed4230ed633725f4c15717d133766e184e099b302f40434cd784a6092c12888a31f91331e7cb863b1f25312e6638c4a9987228c6614cc98a9e1a1a451c8a31dc5331e20484112071330e12682551f81301e733863b1ce90bfe17f863b180d3306742863b1d31328e7ac863b1ee932761ce901e98fb101c2ce4729a34a1ca476b4c79809e01347724c75809a01246fb4c719f8e093c8424c6d80aa09640434c69a642362a632d1a50822100c9e18f9c98c7124c24888ee98bb14dc29c904e98b332ac69f4c538c6e3404249849115f24b3457f409f813e079c0d049b582b2055c0a78ed490e7040c43989b4989b01446c04c4ba092103481a4c479eee3e6477d8f231f4a05640624c419b7e03546dc4c3ba8461c4a619d04904aa403a610ce2726d236d260ccc1901ca03b46d74c199b1e03a47af4c0f981e308460c4c2b892612444f94c2181d2038c6ad4c199b2a03747044c0f81ca03b406f8d6297db2fb47424c09a01e0e648154c079ebe3d9c76984110e51300e760873e97ef3bac1cc8eee97db0e647444be982ba05447304645a0aa14dc8224643a68e380c71045bb8c8a16ec3214be399ae0eea5ebc5d70bd2117a5e9c2cb1ab924ee83f839d1f491da60ab876891373be41ce8ed6882b015c20a80868fd31b4c9e093c68f3f360ca398ece8f0301246fc476982b6053c76c475582a2057c73140d5809e035219ac31702950c4e3a287e885ff39d43948ede8553182c0cac699229d02be36a86d1015e0aa417f81950a6a14dc19a8d21183207140d7841702d614742798be3188e110426084d70afe30cc39981050ea2513a0cac2ff055202bc5eb8c7d0daa1b446958c2101da14e469e8d47082e05ac0d78c09038a313428e84f317da1ad435c844109ae354c664857f032a0574760873285ff0aa45eb8c7d05fe) (q (ReplayFast.packedGroup 6 0x7c2048c47f04d602420f8c1890d5607c2135c5e50bba120a0f8c1f10c6e09aa451c8a3146509ae1c98e2883e31aac27886b509de06c407e81f100a613540438e690da6061c6b6806f0306061400b80330d0e083c105826a9cc326d48da8f671da6399c63e8f5c9c4718dc7324db19b623bcc7118e8d1cc22022620cc41101139ae7868f190aee3ba2734c6371c51310601c874f0ea64a3c168839d25d23102732c6ab1c5139869db874e9c9754243a742b985723da2436c09310d90ebea9b93af0bae0eba714d29b0e253886a0d839d26d2370270cce0d26d2366a601d0111c463a34822905700924d1401c8c02902f447440b905a9bd737ac73196cc9bf3396c9b48de89a43461c20d8d212b8137c688c8ec51cae441c82c8f172256038475847eb8fd615726bacd751fda37c2660ccc11bf10d9e1b38ef49c2f39b4809906d07363dca704d28b0a4e5c32701d4ad039937de8f691f517dd37ae73182a30bc611f26dbc54d0a9617942ee8db69b6736cc79c4ca399463dba198c1ef066207aa6e5ce8d0c763b0a6dcce8f1d8e18ec75e4db5a04a42d431d90a49b673cac31d8f3e9b43055c74b4a5b94b6164452e4d7f88761df2115c22b0b5123066bf90fc8a2b3aa446085149b3303dcae3456f844a15ba1e9c02b07a5027604e889c9b2b570406c828527652d765ae84291761363e2fa8f272c550016002821c995f3e946578fb09b13055c0a88e649b07285c4f192cd143935fe2388e469ad711c47104d518d76327269fc17109e5037e06f80e51acd019e248849500cd34961d984b09a43116c306918708be10c41e94d198732405a5fdcbfb1fe534567cc8d9b1ed23c8c68a80c4988f311c6cd4cf1817632b2670c6110549335e78e8ef70c763c4a663c6972609330e28e8c9c81f303e40214ca99b6a37ac31d8dde993b446482c863b225931a675f8f3d275a377a632c2cf1d0d314e6158872989730ac88c4bff99a6571a5fdc04d1aa636d481d90171e5a091c06249c1870214724d2cfdf1b723aea471c0f5008521ce49d904a8b5b16b40434857a32e3da2412d15708fd1fa6a0f88bf09051e66342833a8f03012c01c87190edf350ca3d47299ece3c7c6c78ec10e6652c2322c439085e14721d7c45b274610bc20d88e3075e11f22ccc5990c891bae7948e8b1c4221cc82346438bb6215a2b1d4d7062d0d9622d802b086a32a2054c43501510c5e2ea85e508b10c2e74c8f8282274504384400582260304002419b84ea208204ec0d91c75001608980050da618dc35a86b90d56334c7d996f1033606ac0db830b0dfe158c0b58d0d0d5611f42ec85e5013a10dc16c884920be4984019430b8e1607140d5863724e64764003419bade218dc6698fb30e161aac35c86b502260014369830b0dfe066c15483650c860c5c16c86d3185a4664a4184831a4217649ca8c672a8a498419143178226001435c870b0c6e1ad4355830b06ca3ecc18b800502261ae438586b50d560e4c1854643800a044c35c870b0c6e334c35a86ab06160d947d986430dd60b6437f86b51f661b4c355819b05521ae461687e928ea3b7c9ca84828dd75364321c00502261ae438586370d6a1aac18583651f66158ea2c8563062f476418b456383d61fa48ec8c2c86cb334c1c995c686173ecc31b8709284647649c7830b1c12001c2b1819306c9158e31b932f06cb380c680430b9f661c240918bfb1bee4c2ca60419bab8203649b741138c6e334c7d982d90c6e00146698fb306ca1c24089816b1a1a1ad4ae186ab0d721b4c76a81270fd22124185822303350c5e6158728822718dc6698fb305b2001431b8cd31f660d94089831703964a7c30886ab0da63b546f995cf1565044e35a8113000a1ae438585630396075428e818928fe334c7d9863705b20aa476f81268227001435a86b90e16158c0e581d50a3a062428381930c6e334c7d983650da6535c20d95c1022616a496a963918ca1ca22b1c63719a63ecc1b2816f2b9e07fa1b2c2d91d110c5e3088fb319a62fec22e82d91d25001600286b5062e0a440e48cb2862f3ecc66980050c6e0dec16c88248613012c3c040d98836546a002c005036203620a6c41b0766087a06cc0d9000a1aac0a68309036a116a184ccd30e120d9430886d3271a18dc7d982d92332106c279806d036a4a7c7349243117e00c47318d5107a505360da93ae81b318dc7d98cd305b21aac369800523321ad40a6863328463b44a4182a90906507c06c414d99a618dc7d982d90da600140d681a70e161aac35c86b5029a0e0c37f83650fd2520c768839306f606d42288309082e0fd4a798d24861334644d29044829b334c31b8fb305b21b4c35586b90d6a1c243b585d30bc60a8c0a6841b2b8213cc1128dcb02ce0cf206cce632a1e0c22002c6ab000a06f418b86ff0c5e18cca2c81ef19c23ecc06c43178da6158c0b383171d9d16661ce8da10a6e41ea2cbd045073a41ea2b1c709000a0e4c06081bd0d6a0a44a3a83830e161ae41bd81c906ea070c4da859708ca11443218d191c8e3c3c2b18f388b2f31941fdc2cf20890bfeac388c3073641aa003c51d0b2e1142002cfb30d561ae435a8cd30da618dc00285d30bc61bfc16c82a3000e053615483090d0a0cdc091c20717fd036635c86ea800f3ecc31786ff0d72106c27981670dd5001635586b5029a) (ReplayFast.packedGroup 6 0xd9c35782d1000e135403e89c100a6316c65d42d1800e01f41b386b503921304066889b185503366ef8f131f4a1e0479e407d819a11041b386af0d6a107c0038637038e07240da851700fa16e42ce84d710ae4b64168459d86ce001c0e48c19036a071c22086bb0d6a13042ce87299cee366c79187291dc109761bd832280fb0d9c0668007039201f412e84d70e8e1ad435788570a2e06d40e3844105a11d1e3a3847e85a30b443d18fb08e8f10bc23e93bb217a531a12ec3670d6a001c0e4825d036a1aec43981c7136a098c22b80cd1be21d1c69e8d148e8f0d9c35a80070392071c35d81b50b3b11042ce45978a42227a066c0070a2e06d40e481c70c120d9c2d185b30d5e1aec35a84f1083e18dc066874700a6135426b8087117e03f442b85970f46355a2cbc4d51b1a382c4cd80a10c6a165a168c7a3223a1254764905b1bd2442c7a1804f05a11d1e22086bb0d6a1f3c4da84b91f4a3da473b8f771b363c8c770892f04a2012c39980c50e8e3e6494388028f9f110435d86b50b3b13042ce85658a6e44c2066c007039218241b385b3088210bc22e85650796119400381c906ce1aec35a87cf06ce13c420f8051010e03344548007039237aa454c05106ce1abc26980af11bd215e5ad87048f9f330c6104367800e07041b387cf10ad228e0ab815d1d09205e4d5851c85a3055c168805a8f9f0d9c3e7881711464e7c31d839b12760cb486948a38a6e447a3e7c007036a0d9c00387cf039232a244dd15f13811f3e42b84c1196a335c3c0c151020a04dc3e7874e872f2024249839686cf001c0e083668e531ca4404459d983216747788f291b5e3a2c080944f0e534a34a58459d873a226c74a8dbb1c96374a1b3cc170da6001c0e48c19036a071c35586b90dd20d9c26a84d71b1a4dfcaa3851d059e11046048e170a6e12e46518c071df605643944367982e1b4c00381c9183206d40e386ab0d721ba427884ef09821e0437f8bed09c2129c28e8441115212541b3837b0b390d9e4da8367134916764518453050a05321b3c53706ce16746dc48a9936a3064454889b05a231046038f9b18fa3e8a454cc33115131064da889b073a310474a4bed982e001c37486b90d56071c0e481b50f021bfc269839117ee2fb428e4bf789a6015c62d4bed89a6015c36986111286266c62f828508ba4ecc6f84781936a306427884ef2a8e508c3b587090a3a4eec1678c0919ba05346e18e61092a048c5fb8bed1dc61e02658c3bd2b59316e0c88cee98a74ac423f4c1d99a2291260bc0070dd23072601cfe905fa3b225adc6d31b191e8e3d18b5b14212f5e30b8c1694f307846944a3381ce02ca4b1c62d289525262fa966e8eab055c3aa48bf88625442430c62d1ff51fa60b18c5a8c1b59c468b422b8b6608aa091c2570245166621b89488b2f35dc430450b8c364b42072c0832839016e072805a88a3184467143658bda32da0d0c5230d46496a003cd51000e06840dc908683431664003c50b034206c431b86b5000e06840de83810e260d9422885971b66343c23281bd08a233046908d051805165e61585968a1706840de908686cb03040d0c00703420d9425391610a1a029c0d38c52814f129ca7996710a16143405385e50daa1aac46f436586ca59022b1c47f0122120c02b8cb086cb0dd41b28f530c6e1aac35a81a1000e0e043898cb3284618cc6ca837b0ac6466404f87e88ac713c435a82a91ea6380c0e6848308fe07fc73184d314f10fee351920686cb06840038c2b07f506860d086112b5d06862788007034207fc22d93a306ca1a6c34c8cf512c50d961b286bf08b64e8c73a86112aad0d963558007034252b42b18bd709de0d9473a84311c1628ca0d0cbd709de0d949d78563000e18dc30681cd117e06843578c9c8343001c2b184ef06ca2f5c0e6919906ea068245fc6ab0e26466477281a08c1b001c34b860d08be0de445f81cc847308e419d4e0b80a6135446f4dcb89aa2462003c0071aa31ae46a8457f88ca160a003c007037a421c00381bd0afd367e1c087129a4303ac07690449a0b0e74842863b20f52696603859d1a0922a67788e8b207a31f48244007800e06e4b7980070b3306e42bfc6b50b32114225fc6e10d1a58321d8c47f09ae07aa003c0072c810e5e946857e8537367c35f85b311523482003c637000e0a6c1c08c3a83cf26940f34007876205bc35a800700a207840ee80f31c461dac38480d7275e00acaa084ef1a220fdc1cb8241097e372c24b82cf1de6053c2ce4397a19e41141cb907a800f052414d800703e50a6e31b829b07261c4a6f8d51f181612a427041d9a48608ac0ec429b87620a6c7114db1a4a252dc27043b1800e07320f3cebb264a3c3a0ecc3b12a3d075e13a8c8c800f075c0ec800703ce59ea6cbc5831cae44ac236911883af06240eb4d21981613822c1cde71d8a395c2c18f169987388470c4caf9c1639c476d8d970b07160c40441d789e213bc0038db100a6075c26b81b101fa021c6618d21195e3ab46f84cc39f5e37c42208ead198616cc9f04df18a2a388468c4db1834e06c40d6800714663ebc6f891191cae44ac6f394b71d5a52a2519c4c1088228ca6cfc6771b3e138268cd05b20823082519c2cf1b6107c668c9030800f07c40f381d91c46508c384961928b2174c2f0845f0d6a1c2c00341f1834e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebe577838515de0dec1d7406580ca2e2459e966315862dd421494b90763539427c406587e601941d8838715b10ec61d88387093e0f7455a406587e61a342258ad916a2019497b862308af30fc2df444b876210ea1f9c3f3176d10ee36d86e687e70ec424f8b6307bb4fdc97b43b18a4614845b143af90a22a52032c065176d09ae1358aee872f2f2c5c38aed176a59841c3849f29ca0afc11384f910761c742e791590a7a0d6c0fa82dd261a44c21c8c5fd29b90d8e7c392f685a3456c225429b8b5e16dc2c788d725025af448e426b8a462b62107c523145907a64fe848b1419079e97b88330e3a2a948aa8ab501a62b6429192ac834f2b6c29181a683b3188c8bf41a7ad1e2b6a086d1fb2ced034e40b9160817716bc9d588d6813b127c25b87c30f4a48e441795b50dc62d62032c52916a1001e0328221000e019414585e50baa00441de96c9017615242a5863709de3ae404e86b901a63524691970515f227ac26b8cda81a706d46d4851c817718dc389809d9a6600441de85490a9619d431b84ef09e201f475c826b05f62be2032c38100c902463a3845e80fb01444714065800e027403e948700fa019404894230c6e1c4c04e810d22be001c07a8051061218dc9ce947505b2034c652829306f6009c21d829b2a3202ea086c06522be01f431b8007013a03d4184947505b2034c149837b045600ac21d8dc52a3e02ee16881cc80fb019404894230c6e1c4c23284c108fe135c03e81b1036a06b42c1407d80ca457c03280912846001c04e83090c6e1c4c23f83f300fa119416582910b7211046fc8e19183a14dc1014091813a01940038637021a1c4c37f809105264cf2048c63700ca027408687130da61bfc3558007061202ec9d8941f0906024414888490a3a0d8ca1081cc821b3a6c0ec40bb8d361c4c37f86d30ac5027603280070c6e027405d81b5034e223461d96f28177019405d86371876001c04e80f505b209649ce931700a2010c33c92288177001c31b8065013a03d416c826704ca096414581e903c2457c1bd82930b5237c4051851d1b5a5464086833a814710bcb64409d80ca11fc26b809d18a6069c0f9409d80ca11fc1f68057014606c40da81ad034e06140c18033181e019423f83f309a6135c232863709820ebc6578d970d561c4c35c86b50dfe0e443698be90ac6083c108820b18ea02740f3849318e2118c2088a5b0a6e0f746be40a380ca0ec40e081bd00ca0ec40dc847f09ae18dc260857f0117536438940658c6e02ec25380650d561c4c1c89671032216cc21e8cfc80cb02ec051808b00c907661ba839480cb001c1848c2b1f4a129c27a81910b66383c06c90ef1896393488e84c1036a071c79e8ebf012601940818f1302fa135c3ac91010a2a36fa05dc0a3000e022c27182cb0c3630ac05d40a3a53e028c04581d8861305bc93441d9800e18dc98b92690526490c148837b06ea17a42f0843108b6547c34c8ab3109236b205dc20303b22872051c0a30a2e07240e381b506ea18dc003828b0d6a16a422b808b1d061c4c36986ab0596138c05d876b0e12186c9dd8dc31be205349bf8d5b1b061ca40ec40bb8c6e001c14586b50b52022c74180bb0e261b4c35582cb09c61bfc5ad8575086212e418483970e53124450780b113c112e602b84d311bd0e5e184861b1b0607661018a0f0b2e28ba051c5170392071c0da81c1011611040038e83043a130425c87a309ae3ec488e8f431e3637a41cb8ec881170764051808a8dd7124c2488b008147001c07a80510c6e1304145939d01ae3294149837b06ea00ac013818501465504a8c8da905a236b40ee81e103ce352c69c8da281170764003863705160a441bd83750dd6022c35587130d721ad49d986d32b8221243948cb91a960e4c1c28da28e5331c483d8e471bb23f7c88b90e91d76012406e840d02b20bf43b6408b86ea0dec14882cb098244646f38e570292125c65c8d4b01163c5c3868345015a4a3409c41d9800e18dc0ec80f501ae0b64149822b005610d4a8f96c883b3001c31b86eb0f021ca40de845b0836225c68888af03b11e0600386b509de0a2c92182910b521d1e218954a8e535bcc375c1c1036a18560a481ea8baf11b42348e068b73205cb7945b3894e57c22cec5f523f22d0a2b2c4a7086657c225cc5150f4637e2231ce5526d23792101c5f51e4e2d0a03ec6170c2a28fa003c00700fa175434085e529ae080c1b3c6e92be20b46b64851c840701f41018c3085731a0434186752b3a0aae3ff851c8407001c0da8637000e01f4a16841f2e2635cc2a485dd08c61aec0e38ccd194e324c6278203184d01f600381c100f907c62eb85e908b903366d4915f087e035a03ec0070392001c0da807d019a0d9c35d86b503e20aac0f482b88557001c06681c703e212e416884d700a60d9c35d86b509e2107c07e8d73010e09042d993e1188e39da0f8c07d019a0d9c35d86b50aca07a4155856506ce1aec35a807d019a07a40f8456585a2033400381c700a60d9c35d86b509e2107c07e8d73010e16cc13193e1059e228c5fd859c85a30b4406684d706ce1ad42b2459d9ade1baa2b2c441059e3462168c07d019a0d9c35d86b503d20ae41b3807d019a07a435a86bb05564e82066c007036a001c1b386bb0d6a13040e480cd038e124c60c80cd0aca1ca203ec007036a) (ReplayFast.packedGroup 6 0x117c04e84e306ea155c34692f7105244fc8bb87592d6e27848df89de8eb314a44f087f513e5155e4f789ff141e0e1c294915522d638da22fc11f013a02ec52292f710621eb40d38a010bfa117c0698a1088bf3eecb3b83bd0ad228e20d3c0bb023e180c219851724e206c422f40bb813a047c05d8557034e0de450a8523143a15945018c250b7228643ac89f4834f02ec1bc811f013a02ec2ab81a7145e4bdc414913f0f0a281c6128c2f14551e162949258834f047c04e80bb034e155a2bfc6a304b5069e291857f0f0a30942dc81a72ada4ab435189fa834f28f40d389fe8f0b148c3c08a0e8aff56d43ee8389044d155e50f83790aad02ee04e857f01760e0422bca1513c6011450e40bb8afe047c04e8381017610ee21d8a2f140e279c97b8c25070e20a43c28a2a8877188c2948a2f08ae279a05dc4e3017610ec3b6c523093e1db402292ad13bd1db64f78beb13fd10ee27185b90ed902ee05d8603087515fe04e8a1f070215fa2c2c51b0b0915fe04e811f0aaf155c51884e3093e291434692f7105e1e9425b83bd142215a42dc8a3917a228022abca312b6a1f7441992f7148912e637089b90dbd02761ba809c87f71b2c351916d24ad069e30e83fa813b0e0408f809d0972069c2ab857f0f9e011459d85b9160a1fd62fe8648808b52e41c38523057e539441d84f90e3601123e7cabd1556148c61285b902762a6c3acd1ef24ad15fe2718ac516ee2cfc1c385230b72089c28e857e8aaf14a431185570aca2af41c3882d1c6e197433492ef1075155e2948ac516ee539475a86670cde4d720d3c37b17162b1c53a81858d1e569204ec11f0972027205dc0cb0b4a061204ec11f013a02ec27187590a3a069c2ab868d25ee20bc41487a5227e1f3c1c394b9243e12dc1de85690fea309457b83c516991fd658f83c5174d1f3e5578c25185e04ea2abc51d034e2d4c302862d0caa1ad42ab41a78a46069c3c0c6db10760e2415f41a78a4613bc27181a7070e089c2bfc71d0a7a44ac82a86b9073a420a0d3c57f034d1d6627186030b721db45a98aaf25ee0e1c414913f243e1d645a7476d8c06148c3948ab724b61a8c09d87598c52169432a47298a46127c1c394e5044e0afc27c87c91076173c211915906b65b2433192888b73380435a810c86c7180c2d788d7017e024205dc09d0c46138c29480bb08760d8c2458b23153e115e34692f7070e115a21dc5292b6a56f42b294e5154d02ee04e811f09c6180c05d85af0ad20ef40c285290c4657642dc8bb10876495c33786632bed02ee08f809d0176138c30186b5030a1aac29486231ea619542f086292d920ef4a8f84a90d0e0b6c21d85b98d1a4bdc41788290f4a44fc90084b688772b6c21d8bb086c714a41b1853b15b61f8c1c3913f1c6d06161e380ca817714a432c86bb0c0613c427786570bc25b2405d81fd2261032e29495b52976539405ec6a30275027606580bd0d6a047c271809d030a13bc2bf418589c6047c05e86b501960274394862d291102760868b5516ca127c04e868d25ee32c42b4410d8c0657aa04ec6030caa178431696c916ca0ef404e40cb823e138c065818517722c9408692f70bfa15a441883bd2ce90616ada95bd0fba4be459c410d97722eb4592810d25ed032e05e86b5023e13c427784e30c0606140208569077a0f2c11586550196021c4e489930d1a16fa065c06b03fa02fc07e93af019606d40e38225128600ca0c2c11f0c0616e405e86b50d56138c7a986550bc25b241de951f09521a1c16d818525ee1d1e414917705370e14b32418597722f0c34885be817b02f408f84f109de138c0c2829b2a661ca214dc62d0e8e0a6cb16474792c617642ab429b8536272446b472996aa2d945808bd116b106167008b5516ca250424f868d25ee20bc3d284b7077a061446b8658830b180c05f93bb0cad02f608f87290a3a196433984f109de1abc35d85b70b4a16bc3a388d71a2218141bd80bd109207340c281830eb21a1c64682750546097494c475982ea35043a385b905b64e2c151826d235609d41b080330f1635b419e87dd070656d48de8bb88e5313c427186590b5e1ca21a9c353010d1ca63a386030b1e235c05f865727760ef439447479392269c4c985f912251ca6232872917862eb404ec68d01391ca634885bf18262ee22dfc49f1d6656d22dccadd15e2160e97d95b487db0fb4430457f8ad205246d84565a41e1b7c41492390ac744fc40944b989de129caef95fb031257c40e480d90ad2398c12e82171032472a231c149279910ee351935c87e7168c154411f86ea047a0f3c68f237d047e08f86ab0e261ba4714411f8876001c271838107e6034c08f8a43143629044fe84631419047e1f980d3094e13d4afd8189038e07240e08da92ce230643fa811f03ce2c2c8a88b3c83cf35ec0f3838709721a3497b94b9105e20a43d2913f22ee12ec9a6810326ce3d5a25ccb3522a22d820f3c1e715d9118e3468529237d047e5c48b63166e2a546bd848b1d7e377c08f936687e714741cb8065075e44acb3183f304d5112e4b78b2e8877367c1ba85651eda001c21d8a1b148228b452189ed070e0f7221dcf6d09de001c271839700ca10ec4af8b892cc644ac0e481c12cba201489843f3a5ee0e1c1f9443b800e01941d7838925ee0fce414896f227e58fa1eec5230875)) (q (ReplayFast.packedGroup 6 0xfbe2f987ea8527565ca4783ef05252ace214842715312aae35283872c760e7c41d43fb8a8a0fea11bc387046d26eeb4095ba90bb09c49b0475f85ca0c7a1f4c63107d216ac2c34115822a543a39dccfb1041142e138838518c9139e318850a891308c4a6d424f8d9e0b7434a873a84371a342fe8443105e1e9441887ad1a6a127421283c52d7a26ec98d84b7089e1224127821b09ce1d7c42e4a6f8b1e065251fc7c5247d131684e9099098a3bf24fdd177070a5634b134467870e1f148e08271059e56ecb2584671d0d27ce346868b157d27ae35394db2d4a4f324e0d6731d022182164c2c92a99134626891dc93730ef40ca49b588565a1a1afc38b06bd26ae3808569079600ca4d2c58f1a7506760ce940d197d0e7e24e839e8edb1a649ef439f8d2a1db2168c38b05a20e7a4cdc1ef065a07aa4c3c2cf0589065e340819686bf4d7c8ad835e92eb2d7c85b41978d06065cace49638bb2178432845df8bbe17a4241493b96be44aa48ac6770d7d238eb74965a91871d543b48e6e917f037c06e8e0c8027092400948b1968622a697b8a1a914700441de8f0a913f098419e41e9985607a242bc89f18b2215a44fcc591f51226e2ec85e10ca907962d281e4912f0bbc19c42398d0a08e2446c6f10e2521ce744948890db176c2f1865490af3ec42998fa490371ab40b294a2857321b49fe934483371b5421c819b05710bae17591ae8c174da4717456f8c1615ba006c3d707aa02146794003a1e244942aa8fe28003003400087190e7e000c9a1467f8cfe0ce232dc4a10852196a154c2a9045d1bae5fc96a284d31bac13448198d364f5240bc68d0d161a3c5374803a1aa433c29c8f8c8fff13343e7d32726591db616e881a8ecb1b3c4ba47298926369a380c22500810d4e1aa83528acb19dc35e44578aca115c29a8537221915967d385651f55171646b86bc8b3f093c2cf45658a663e7a243c2750065115e88a85392241112e12991ba88774e0436143f78daa49021eed20f22a50ebe272859a872f3f943ee822686c742a47bf853921450bfe2da836285f71a941ac42b98c0a489a155c5d90bc2195a135d5cf029218bc7134269966e122c5b1424b84a6092c1228fb68483230c17f8f70828b148c24f85c48177442c8978577201502d620f8654813b106c22d4065802210342008d1a802f005c1108064802f01942f285b306ea005c03280bb04d21c3c04e80b48177019400b8011007a13bc2f2868109e2001cb7382690d6a1ae405d826b12c6021c120814500c245346368c81193e323c6a48cc5186e01340a9859e828b17743b28145242e315a135c6810a9615341fb91ca84d3019434096e7002219d427884ef017609a403e80f9180a348c5f394ab1a8909a60328269002d02ee2778065287e0aaa00bc37500ca005c2f285b2802f13bc032943f0a92152c003837b0572005c75c80bb04d50ae600387ff143509ae14585490a9602d43898b2f05f61a8c30e8ae116f65a4c5df401789de0194a1f85dd0d02001c271826b0e021ae4b738709002e50dc0de81b914f1005e00b82b884d7152c05a8713165e0e5c351861d1aaa598cb49826a8613499c7274293847a00ca140c6a3130d032e24f961a80cb0dd403292b50702032c0038a1b06f61ffa065c065000e0decaee86ab0176129cb388cbb0312316a05dc7cf29b202ea032c38100c9027622b84e3013a032c022843a81974bdc41787a50d1a279c24f876d0aca12dc30180a313c1027650e89ef145e1db4301872880cb019404e84f109de0a4c14080cb03ce121c4a6804512c9032e27784f1013a0194149828105aa0b5c0f38d0d090e240c1c380cb25ee01144148989227e30ba065c98f0bfe032c48a96ef1271028e1de80a2852759c40f3428189de13c404e806506f6079c24389c9030a22c20f3c2d505ae021a032c381000e1c4c0328a1b013a1c4c0328309000e0e54520828125ee27b41c48829227e45dc0f3934c8503001c5214065813a001c0328b89170e2b0c022828116e9019604e8065050359c4253828b050257ec0c485b30322071cb608943087a53d401941e79f2214dc8694065800e079c5db8bb515b24bdc414913f00ca0e1c90f844a83cf001c0f38293075e0e241ee43af800e0eba149cbcb15da59841c390dc83cf001c04e84e30706079c1ee83ae83cf0e0c5e58aed0bfe2cd41498728813b0dd404e40a7945a1484506409d8702027400381e7014e200c40b8a1a814f027425385b30bc21c0438486ab014e32ec5ad81b517ee1382401c09d1006205e315870f29fd200e0f3809d000e1ffc40192f7105220bc0038a2d24721e943468dcb09c6127cada84bb141a0474172834d0eba0cec4b780629007001c52047ff94824bdc414917713da519c4ec41e7813a001c95a81e70f9f2e1c95a8ac3070a21442abc37b14e1079e2ab81e68eb306243064557813a117e0c483932a8d079e04e800729b24ad41bd80ba834f0e4c231411f818607d4ad940bb81764bdc414923922ee047cada8ab528ce299a08fcad901a7519c54140bb95da2ed45b08a9328ce49acada409d823e02ec7e781a701760274271845f094e24cc9e480d3143e287450189cf13ea14a40f3445f8176117c04e81a7143e278c50e8a03070e14a471b883b11320dec4e7445fa3ee034a0d3c0bb023e3f3c05d81a701a6) (q (ReplayFast.packedGroup 6 0x251c0588abc93431aa4a5f49838d1e273a262c5f70bf62dea261c4c509862d524b9c2cf176924ce1678b608a5f14bc50740118022305a493c011184124960088c0885130044144419b8022066a48cc0112941206e008881a852b004414a43f780220fda40cc011103123f6008940e91d700448ba48df8022528a2bac0110ae9045e0088116850b0044142433580220cd22c0c0110b012126008884890d7004443548bf802258e2455c011270111ee008847a914b004446f48a3802232ea072c01101c92176008900c8fd7004468147cd8022486a3bbc01123351cde00893768ddb00449b546b1802223aa343c01112651a0e00891988d0300449fa467b8022526214fc011053d19d600889188caf004498145ef8022417a2f3c0112345177600891a88bab00442f745cd80221a1a2e2c52f0eee45a4b56431f8b1e0c7a244d21f0af60e0c244459f8bb6178c3284319a5aa08b435b83188a9f00ac018843d1041153662d959c8a9730fc3364549944a14b45174035805a00d226ecaaf124e2494058443b870e279a20cd4850f850d9e008843a863f08c4b01431d80c6007218bc4191bdd0c4e312885c861b18943f542c78d0a316a15bc0ab117d088606e82b680c3186c030414d8cee05320cbccf1235d06360248f0680cf125c033410f8bee38e2084c10f1c0903fe01d859e818b1a442e6409b8d4e1f32032c52b1cf5017e202805e80c30e148e34013880e004a02dcb070eea2c22008c01100c201c402d86812dce36f2008c01100c2015c029805b09ba06fc4518bfd11f9004600883bd062e0184029805709ba03fc47e406180ca018466f406580c2016c04d8683037606fc45180650212016c03085d50cea1ae49aa86ed032e147204dc0610cea03143608c8501361754642805b0bce1a0c0c691af28920a820c6c5e70baa3ef2084d1af1155031e5398a61078a2a2a062c06119be016c0b68675037e228c0629269032e0c72062c06100cb175402d85e7037e0a92030c061002e016c0b785dd037a07040dc8d1f19a607fc53c8db70e122d7c6a2406180b606e4030806500b6070400883bd062e0a2c2a481bd1a6e35246918be718365c1422384b5160d0196030867500ca1b0404dc1090c9e4e72032c06100b6200433a86b701f605b42e2939c80c3179c2ea80610cea1b0c186806480c3016c0dc809b00c21a0c618831e813751242f385d500cb0a8c0de805a80c31adc978805b0bce1754a1a93a680b70194452805b19be31cc03080650626016c34181af038a026c18d891f04be321ca2880f517d21794189806519b5026e030805b038a22aa030c0650626308c02d8c4318e6031435a8011077a179c2ea854b0a9e517406381cf03aa026c6418c8f16b6327c03089be818f031c032831300b6308c2f387ee818f088428e86830cea1a042a7854d031a5672032cc730d723534032805b0cf5019602d83130d060b1c8ca828d03aa0c4c02d8683058e465414688a300b6175433a8c730d721bb41898683058e46541468065018e34fa032c05b00e20192163c31300b651bc1638c730d761ae42ee85d50ca230cc189cc73018a016c35c8c2c818f147402d967100c9031602d8ce880cb153c2a6851d031a072a02dc54b0a9a31cc00b8aeb018e1ad403283130d720d9c0e186b1051603140d6805a8bcb3714a4a94da80b700446378d23198a31c45f38c4902ba111c02d4367818a152c2a68c73002e2bac18986b10516004401e80c70d721ad41108c6f191e2d6c6a489a10b3e18dc6038712862731cc06386b9018a50da063cd4d018b071c0628011077a179434085d50cea031c1b386be818f031463986b5062606d406343138bba15242ea854b1846098c32b96f6818f031463986b5018e152c2a6801715d61ac40088c7b1a66324c6138c4f199a09341899286818f031463986b5286503160da8c730d760c3435c854b0a9a005c57587370392260ca2880c7002200f463d8d33184e313c5f8815701891ac6a2886b08cf7071461b430d80220ef4340867b0a9219d4130830d199123f6008854911fa25141e28972861f0c3cb144c3b83d621ba61bd45b058d30ce13291d898630deca244c2b84c65bda610c22304fe340a60ec389070a2aa260bc029003e009c13c8d029813192c2ba489d8cf22274a494b4f969e408a603c0070009301660595d4969f358c85142b5856a2d3a5fdcaa507162cda5fcc24901a92fde31282c496b72d6c0ae8da096b73dc40ac8e70957f14e47bc43c7821a180c1e38dc2856b0ac415a42b39fee40641598e2c8eab3df45ad8abe881f180c44d845c853b1d54207428985120a742f74bed80663234b4a4beba21a3aec25a90e8918734041c3826891832304234846d1c85175e2eb8d808ed314cc7b0440f8ed2230c0aa8e5e881b01340258ee68817103c2059111081a439a207c40f08121044879424597d64144122900697d709241298fee8817102c20990ec97d313c427780868b5b0f2c9dd45ab8b5616b215ac2b51c292d661108b5896b714d42998f7a96b309dc3078e891d2617ba5aad0ab098e3c0a5a7d4171c3d2be6590848b16a1158e248853f0fca1f8c3eb856290971a9c42547f7a2b21fea268c68509360f7c35387cb0fee134255fd0a50a723e023f5c38b061259920cec38d033916c634c85b12305130e26184c91dfd) (ReplayFast.packedGroup 6 0xccc8dd84050ea103560298dfd0992035408293251be904164048d67006e132402b8e45004a01c441582b7020a101c2008e5d1c820f3c9bd94c70882384c2a880410ec50416264805500a638746fe8153102e04146ff81ad1c6120ae0dd8e569013070c71840d59056384c06a82971c61035617b80231056384c264805500a638741238dfd02a6015c72283331ace00dc4468df510121d4c718828b075a039c49f80d508023974449d48b1c81223617b962890570bf46fa8e31038e395a264c0571c8a014c6fe84c91cb51d8e02a8e1d00a637f4035806f105637d4b1482f719961d8c3998a3310f30b641d6482b85fa4c9240bc24717bd1d4635d8e508e0f005c66945dd809a44d22d6c1611b8a135440c43ad875a4e847b4454b802e13ca269c1512691114e00b8fb2875b40a40e0905885eb181400842f390f237ea059c5ad005209dc1ba93b9030e062c30882f50bba030465087cd102e0bcc6f980b30fd2075428d8423070605d43f782252a161e8c1d689d3142a28c45038a2f14521a54311854a875b13f43ee8833044e291497b8a1e81670dd42d682772772061c30888170fde08946f980c101660754048808324d102ce1ba85ad04ee1fbc40b822501660dd413b87ef105637ca059c0c10c220dd42d693b9030e00a46f994870352303c13b818b05ea1774229851b19421f3440b87ef040e082c01880b30f9a215c36b86bb0d6616242e687070962134c3d185150176282a059c6b9053a542c6f980c11aa611040c586d70e261e8c32788fd081612c42608751016635d46c28dd5075a37823a8c733251e1d4409c8ee919163c62415c25f1dbd205e1ba93b904ee1fbc11280c1035e460422d42f58bc20dd42d693b91be609dc3f782250062097c0609243277606a467a951f05b2192c42b418b85ea062c8a545ada9aa03041ba827726ae0d948f4818b031e16b4019437d87060df240ac5fd102e110a3e7c91d12da264c3b089a68237046c3f984b50b351f0600b86c28f7f20641728d648f43429c85b85371f091dfe41588de8eaf014c60a471783d2353a31cd2f1136e30ac9764563884e18e41368e3e8a8352dc6d884ef09bd133e1c28bd487c71c2c8bc43b1911a59e21bcd3930c1e530a17dc9b726164bc42da93ca8527146c94d417b8a5256d43ee85630736089a04bd59700ae0a4a033c17b00ce04ac29386a5012e0e248f6883d0f9620fc8e086170c6e0de48c585cf246227d48be8da707b207a423f80c3130d05ee0338ea706f248c44fc409780ce0de41c4812b0d8e0d5c487881516421a9429686f910821c7441d87d7107a1f2c25084fb0dde13e4585842d09ca4a44266917d0a7607e4082840302f612643e0875a80cf025c17d80672be60bec1bf86c7071204ac3528b210a5a1be4420871d10761f5c41e87cb0942242448684fb0dde13e4585817902ee173c21584e5252245f429d81f903ee100c59384990f7e0b343d087171a3a08d41f14067812e0bec1c4812b0d4a47b441f91c10762163c03395f325aa2c1458386ef0b222bcc584948f04620182033c12b093a163c352838923da20ec3eb883d0f9620fc8e082fb05ee149c272917d099e57cc96a8da7252215040fb8b1d12021fc4215806700c10ec60958389012e0becaf983b08a8320f43e585270d4a13343d286910f9d0ec635291ed107e1f1430b951d0b8217cc8c5887b16390bee1c4812b0d4a0bec06d8a5f23da20fc41d87c50fae1a5c1d8887f14b21fc42e0951c87630bec095838901b6297c34b86a523da20ec3eb883d0f9620fc8e086171126225443f8a5514b235643f8842b252207dc6d3917d0b9e18ec1608067849215dc03342fb85f604aa04bc3890256189445986a50762291c1bf86c715362a9424e84e50a4e2ba4167883f107a20ec42091c10f8a1f2c3eb871d099a473c9c985190a7a369c54f81f903ee100c2a084f9012e04142e785c102f60b04a8e875719150ec634b86a50a4e3d2441e883b0f961f5c94d8527116622dc35286cb0a322a6c54f849d0d2a1334973814509f2025c08282df13690df60ba8d9082570df4095962f13ed0df64fb95e9153a0d1e1ab812b068e2c5c36380cf16262c5458d86a306fa0d6452b43478d2e0b3c1a38b1b0e16001497886c114ae0d0438643478d2e23ec47c83470b8221fc5818b110a46127c1d84347870a0b3c30d827126ca0e940fc83a102ba1bdc406951d0c82095424a853723760c343bf82dd068d2c4e3888c3082572a7447c8b1902562c4c2fc864916362f6c616412b96322a7434c812b17c20b3c58b92d51ce6295c58d83590d46231c58a4be182560e145f08341069a1c3452b412b8b1e16bc58b8eed101e456438d812b05352f8634c82710d8630dc58d86490bea4b5458b8be11852295a5f0c6250f12499c8e08843243e0b045f08b14986f39cc0028b1698630874616d2b5162d309e7da84f8984712442cb4af98a3e128426684e5264e12ea18dcaf90926124457b42e985d20c6a610c1e70c0a09dc1ba94d1054a098c66c448784f2121a60dd3271d91305ea4e909e9097476c4254c09a9b6018c97643f98c5a0fe25fec679066d2fc6928883680cb0f7c0324be780c60cea5bdc6050ca12d6e63396b900652d5686b90c1096a3aaa575d60703d9012605880490a150c6e111831a94f317dc18949bf9296)))) (q (q (ReplayFast.packedGroup 6 0x1a860078d068be3003c56f459b801e1faa2bfc00f19fd14060078cfc89d3003c46944c7801e33ea24cc00f19dd11be00786a088d7003c6764451801e339a1eec00f08a10f3e0078cce875f003c65e4365801e0d92190c00f06410dae0078ca484fb003c13e42f3801e326a14bc00f19310a4e0078c9683ef003c64841cf801e32320d0c00f191105ee0078c7e82a7003c402411b801e31da071c00f100103560078c6a8177003c6334087801e317a038c00f104100ce007803280df003c043406d98ba410a035cc5d208d015e02b90d70a72434202bc5352da10156007862b08a1014e34184b080a313a40fb853c808f3d943a88f5e804b45cc37a40238c661f3200fc5fb02a5003e00f800f10f2015445c8934801f008c035800f1bba014402b847f07122502007c06b004618dc00f8057004a014403880d521a6432c201800f1d5e01b42208047079e4312007c023003e434c02b90cb00a63c24201805101aa038c00790dc80db038c24c87bb0f7a4a7494793451fda3cd40d58dce808f111c86d81c51b9d008e00f805700a2008c23f8515256a250429185270f31008e95a804700462504035c01f00ab014402b8514808f007c011805100ae596c21c88e30b1e16bcb778e9b0f9d008e1c1801f00ae0154028890308fe1454885900b004624c42bb883f107602ec69a871b0b5e24ac02386e31271011e7b688ef1d462482011d2571c6e24c2010c1cf052e073200fc05100ae11fc036886500a2015c23f806d00d624e408d95b7117a21140238021003e008c01280b10e1e5b92036c11b00d6015c029806f034201b429282930a8a0bcc26f89711302575c1b78945025605ec46242f38a4a068402392b50afe0014603967106d6263c42380b1119101b608d806f03420ebc036849105e6301c85242f380ae43fc0288e4900a60bcc26f859b02aa131c4b8966d03123cea036c06d00ae0144038898b2ce213cc449859a875f1c3c08d41a1add6015c43b88812ce221bc29283df21fe1244387888482f71a342fe8fc52c4e20a2037c52102365bac035805700a205ec2cd81a1092243fc2cb86b512ae11ac03741a1a56a26f435a895f0d1a268c4d885bf0be226e44ce417b823605ec02b805309c6137c0d0870f12f9068602b805100d6014c27184df1302204c17984910bea43fc4d1805f0fe6071c852417b80a2015c02982f3098205ec248800510fa43fa0bdc4a109825bacb4287d90f961c3c4d683df0d4e224c265411b80d6068408d817b08de0f7429584c100da015c028807109e60ebc4b6446f80d6046c0bd81a108de2614290875709c625b434689b10b7e201c4d383bd110511be035811b02f606842378057240625f44a2890323be1a8c4bb417b834225944e485012b6a26043ee96e702f6089a280c6ef1391046e08d85012ce22532280c11b00d6068402b8051102601b402b805100a601c44b6894d128a13cc29485170b360bcc47b84c71fb9046e03581a100da015c02880711026046c4c9852908de25c427983ae88df0154029846e823700940388517079e59c408d85290a4a261208dc07100da13cc02b805100a6166c08d84e5037606bc61d43d18a0253520d0c05100ae11fc49c894107a2248402880530342248c9f58955125207d4b3388648343015c48196711262068449443d19272250449a89210d1a0f444ca85230f33248cb38892887a3185c3469697132a20a4491913f246e5b9c0bdc38307a101ae0bd871100d511ae02a80510aee386c235900080df015c02891091cb211ac88d406b80a2015c23f806b0e162502035c70b138612444e1806b00ae014403782d9059e40f46b588088aff25f4b38898a85275bac4bb9671131105ee028805708fe014c0bd89210e2224d430b857f09be0a4c27289228aff1a5c490805700aa1ad4b7880170b1659c49318931125215fc47742938d2e014402b847f00a6137c4918527221e0a4c631417b8e22015402986970a5205ec237c7572dce1ae43cc417b80a2015c02982f300da01c4279859b1126124472490ff098e11bc4a2838110fe498c4b8812b02a205ec51f489392fa13944af480980ae0144404903e90f318dc035806f059e21e2446c6192cad20ae21486630cde148461348178a423ad2409c8c11199169e0e885a703a92026712846b208d1da6831905d0a6e3daa3b1c53320a91d4629b87688b271a3497b882f0f4a4cb43e584c9a64e1332246c2cf0bea1b3c30d8271070a1234221865f0cc6133c14d80c32a761e22246c2710c361b3c4188829238245dc743958d018654ea20ec69b195a1732202c493084e172a0ebc6110baa09e40eb4401a602001436143ef885e18442ea43338bee124c194c9bb28cd0c3e40685932672030ca0f42b78d2a563a0cdc59107dd004630286d50022066a121c439031220820d6c619084a123423b41738a2e574a0a9c49f084e463a0a8c5230fb620fc5e784f881ef03dc0ff41358652136a082c7db107e204a06fd2bb25aa107435a93e68003012c071800081ab035471881c11cad035671880d51c56383406f8105061e37d206fc0df01d60a441d6410580a637f4080803902a205cc993813505ee1d4c0298dfd029e035471580571c8a015470e802317f2397408286bb0486394470984b51125041602a8e1d00ae39140298dfd029e2fe472e80d51c56) (ReplayFast.packedGroup 6 0x146c06980730156016c5c48095044e0afc3ee883b2c86456424d92c90cd600942e184c5106e58bc56187fb05ca29c204ac383070e378c5614025884e2e244ae89590d9a590c27e849b0cce128c252802509c6025459e93ef01be2cba04ad643094a128c21384fd0d9a188c04a8104804b2e240ca8b3d0916188c0124195832a25bc5c04195971225744ac80dfa4ae187441f80958fc20254138826f2d0d02ae03980d30762146c1bf86c70702127c06f8691032a02acada8e7925ce13e457e890d12122cdc15b81750b9e108c2e38227057e1c743e4883f107a470418c84b7097614ec29e83c302ae03b492a8b27165e0b3411982c086330b0c59b84e312de07dc59793b90d462a943b28a5f0543088c97640ab832a037c03980d30762146c1bf83810fba02ac59b82b7044d02ae3ef871f0fb61eb430784270ec2459c1e285fb24fe38fc2c784e3262a112410a827704f209d405585390d2e049c36181f705960d0446183a6832b037c03980d30762146c1c0860f0e16109c73c916724fe1f6c272803b1c7e2e8c4bd826d17c9037e03980d30762146c06f84c1032a344c38540df86fe0ec428d80730542034c36880df166e39e43ef92672c5e2bbc97582f9a8ce2a5206fc37f0762146c03982a10702331c069821d0256037c52f87d32c5e2a9215bc383070e378c55242a197822ca42ff8383070e378c570419580e6034c1d8851b070213043858e790fba21040ca96b5178106566638e790fba2104272860f06320654b5a8a94832b39e43ec84e50d9a1a5486f932d077a04741f98195165e1ad435b82f9056d01ce069837f0d8e0e041408bb7063601cc5d4918905422e3c27286a50df220f441d87a506322a0c1cf962f15b10c6618c92bb023a3152039c37f0d8e2edc18d83810762146c590828101a6183c2d181d916a201cc5c786a5083242ea0ecc6cb03b10c6e1c183871bc62b62150c38106fe1b1c1d8851b01a601cc18d90a480e71b1c0398bb681a70dfc36387710542148c2948b5100e71b1c4b78b2f185e20ec8ac95e902922b6403980d28eaf1fcc0fb42a186fe1b1c3b883b10a360e0430786d1176e2e2459b84270a42127c5b1869705861d5c271853303ee09d40a485410ade2f0434883c50bf6156c062858f042a1b0c1538c3305411d5e0a482c3166e2e242a08599108a073c3ab484584ea15bc5e08691078a38fcadf4771aa2a2edc28f8ba28e17019c59b46c78a320ec22e4c1cf106d168e13685c90b9e48dc71f883e87630e0430783b086ff0dfc51684678d2e21fa1bfca1b07021a5c423926313fa290c10ec3890bfd033e2f7813080b7211410e8b0f0712033c167837f161a185c31b805b0ee209c431f94e308ce2c1c2d18b09243e20ec43d91590ff629521bfc0cf06fe29549cd88350e3e20a489f88310f8a17d410e8b0f059e0e24add950d2d690dfe4fa821d161e21e4a758a9a843b033c10e870b019e27d447888f5161a02c4adb8a9a86ef0624b6040cf819e4ad458540cf819e2c3c1bb8b090c421a8c1c48b0d23d620ec38d837f14aa21e454d83710dc62c1a1bfd2cf16190dde5858b0f019e2c2435186c706ee0dfc52a43778d8e0d641bb8a9a819f2c2c06792b5161d033e0678845953658bc4fa40cf819e21f23b8c617070e203489f921f23d65a8c58486a5025625bc2948af288cf1a5c43f82810a460e0485a805b870e163c2338b090d46016c585859123da2c1c441883a80b7119c422805b01b62c3202dc38700b5119e3b88b0708ce2c2c067886488cf1dc458385f308ce192458644678ee22c1c2f985430b1e1a5c033887f26020a04579846702091dc62c78845161622045869033296e162c11880610ee2220e8ac946725aa2952440c845116a2c2a43ecb0d10f319242fa85f9160e21145854865961a17e432448458d3221144638b08908b0e1c90f883b10ca2c3444c884490cb20ec8ac8bf528ce2952422d4af14a91eae1ec94b714de15e236cc427092618f2140c7ab0db22de4140884516ed1b664328b750f56208436c8a6d16ee2af46ee8e7307062dc4437c5f929b921963d58821137e2dda36cc37b0db11eae1c086d990ca1b643d58b76908b20843248abc8db31b644228b788db3208455e86d910dd21de091870890cb21145bc887716ea208455e8947129602c4167886516ed21de4228b7910422af43638b7710df0a0432448658c2e208455e83870a362c14b2a8c3510192116423884516ed211e3858cc6908b208455e894712964ad40588b7490430dd49188a1485032ddc2fc8b71104220a450a9177050229b4b178c2915790a06410882922ee44fc5bb8371157a0a04b5b482196ee20843718b7106424b3c536482196ee4c4458242818a4e14a45b38b3b12de0a045b94809802e0cd60b383348fa70b7418641698bde05a220ec15f0fa5003e007841c83af003c0eb4011801e0042121c00f048502ce00780b2890f003c2434807801e2d6a402c00f18411536007854c8a9f003c2a742eb801e0baa240c00f0901200600789268b57003c2d547f3801e2fa23f5c00f17d91cee007873a8f9f003c4d54353801e0d4a17fc00f05fd079e00781e6858f003c16340f9801e03e20cbc00f032d029600780a48ac3003c2b047bd801e22ba021c00f00851eee00788d68f33003c6884757801e22923a8c00f1a11)) (q (ReplayFast.packedGroup 6 0xf0c3f287a50a7612ec0768121164d057e00f8025167217e42908b011402147c58d85430d9a1b8c418882922ee3094599962f1552188413896352c11056e24f801f0d26109c3b088270a66069209fc49f078a25fc0ad84b6803f29d409f8a63060629ac24f85511a82007c413815f0b1e2f4454a8a970c0218b43888650827f298c53a830314d615446a083c5084e138c2728a7d027e14cc5e8855b152e163c34b93010d7a2a443888591152904fe2a88a7509ca29f409f8a63078a13d487a8d0b0a3a2a5438890f8845f07cc0f680f301ad057e2498a6282a3109c0af413193de550c520400f894e0644007412d8916202c8b7853a816f0a54b394095894214b41fd406792de2882012c60f0da20e040128637012a408434f83e3026202dc08e81af038a53a40c3955902a2016c40c806704de2cb43488c1d0c360b3c138812d0186514c162802b0ee6073c3d2932d163504b603383e302a2025481080b7025a183c1c0869f038a061c01281bb00b60d34af98b252ab22cb42f9822f035e1b4440c8d7f00660edc23f422f8c6e2c041348e7f0329019e04a86d1004a18dc307869f07c620640a88381026202dc0e28187035e53a40dd902100ce073c01594531afe0d3431b8615072a1c5a0a8c381004a0254307869f07c655640a880b7038a061c0d794e9025a0474af990210da2206412d822f01760a4c3188c45090d08be31b826919aa08ba12dc0250c1e025434f83e3070255640a880b7035e53a408e95f30da22ef4117c5f704b608bc5d6840515c9096e2fb8281080a2b1a0a8c0250c2e1b2c2fb860f0702025434f80b7038a061caf986d104b60a042138493231605443e2864105960de4015826d1072037c5b4425b804a17dc04a860f07021a7c05b81c5030e06bca7495f30da20adc40c849b0926369c12d8b8d039e56ec514880f101a0b0c3eb913f057d096e24986170d9617dc213825b0bfe054433287c5055a1f8215fd64315aa2d341c38c50856f025405b811d07021b44117c3c50d224bb440c821509363f4a0c3c2752a5902de04a8381261500ae0158027016e0bca0bdc2811fca2dba098c095070201ca082c0e3039502561c088470702183c3788105012a06cca6a4105812a02cc13b818b004a18dc1c0860f0da22d64153939d262e097c0988c4d00de03ec0e5818f030e089401988eb02f649441db8104830f0e0404a818b004a18dc3688b59262e04c49ce82770c1e0a9c12f806f01f6072c0c38175042a0b2c15b80b31d4e0c8c9c5822f2b9200c41c188eb093612c415f82df05c10afe2fb82bf1b22016a170c61717de37dc408880d0cba1a8c3c7913f0aba48dc29187a3243a2e9a16fc3830b1e0b7c3c889f885bf185c16f87a3291e595440686a927a50b7e30b96a3107e1f14b2a42bf8bee17cc58e42b7812a57a4a6a817505da0adc059818b1d4e009431b83810c1e1b4437888eb17ba06cc10a832316b20b2c12f822f006212c415f921d04d21e8c85242bf8c360afc4108b25175a54942c88bb2857f287c500895b14710ade04a818b004a18dc1c0860f0da2181c11595e911d60bb4a6a8bdd0366063c1128b59006605ec42e83b7076604162f3847f07e618d204ac381108e025408280250c6e0ec428d8519164a2b741998a8684e717bc34181ca832b56d4a35888c812b065408280250c6e09cc1f183b10a36298c48b891b00b61a5416e946729a6384430d82cf099e1e243c3878b06820d0c1a281f9140247043d287dd0e3a0184ada823116020b0c04a83470a3e1394b5594450a7610243a5409582924a642a0809484e706540828381108e09be01286370762146c554419589ea04140128381084e17dc0ca849307c623844728ac72b7608cc40785211b0e1ea455c89f108920b0c1de83c515ca1a748c4856f20661ad40fb42338bee124cadd880f0fae0b3c30d8427021e3b2c27e826f04e6128c2529686832b04140128381108e17dc27a83330c360b3c1388405021e151429083ab152225bc5354105804a0e04233869724c604140ca823314f20ada0afc5f70c2e462c29184930bfe057a15bc38700b6078e24f81e284670e04307869724c6009430b85cf0b82109c21480670df60e1c41f883b23821fe43e291590ff6294c285951d12de030c52d8a5d0f5611fa0afc2271abe4cc40af86ea83c7148c73e822682bf1f743d7815f082613b40fc84fd2ad6078c3e8419587021a5c93180250466124c0ca423380ce296416e87d326ba14a43518af712de2c7a0cac387050200946d38233032a17dc19995bb14ca095eb24880c84670ccc53b4195870e00940ca896f046506562fb921f032a20fa119c333150104161c0869724c6119c012810505022a7c2fb84931b4e2b241c495bb101a44fcb5a921f0a5204ec4b78aae820b0e0434b9263004a041402d84270bee124c0a881958f8a56ea082c52304660e0434b9263004a185c082813b12de0652119c3810c1e1a5c93180250c2e019c2138e7923161f6c2b186d91595065624f8ab309f21f740ca884107125ab20caccb91566185c54c81511a1618f45584105893e15143519257240e20f441d88b3116e291c4e287d705be0b849738a4d09f1037e0e7881881b7095c44f40d3a356578a055c69b11bd02562cc8500804b036c0124073869208a42c640258702211c1bf86d10762) (q (ReplayFast.packedGroup 6 0x4852131d27d28a6181442e425f88da11a471940918c22024212acbf107ad09461c289f0826b1a1409a424d9f964182123c1930afd017e0f4805e8433141428e405780ae3e2c7c48f8e841308245a8851f168d08262928521171d08162a48a4480bf44345f58f0f21fa017c75d41d7838201a20d2c3fd2c01063674f90a91e02426c849805e82fb1814153415b83ce58b20acc9150a25053e02088bf12a5052e81b9075073a3e5205ec6250c9202f4a6f404f895a0eea026c04f009a3ffa0a2c6790d7d048634a8120801f1b54007406780ce1e8a015c37b005504de33e81d6824b0f74059411b8d9a0512088c6ab1091042e5e1801f177103be301845881db29841688aa681d3007c51c40dd810e490a049c5232d7d023600b86c080d30374018c08d1e0a042c7528031010a106c20b841f213e42cca3d90b9214e0234782810b1d4a053c01c874f0ea61d140348bf907c23fe47e68207115a0bdc154406981da03a40498f848063429c0468f0502163a94080814f0f4236f426081370ea601a4018932480d30234782810b1d4a053c01c804b01c61aec1d690b901de1044225403185ee0234782810b1d4a053c01c804b20ca01a406283ad01de09448dd82870822425401890b8821704943d040f3853e2bd2046c7a1011a037685690a70a6642da05bd2f11b89024e0df8dc8811b024c0a48d99214e046c7998dc9011a024c26b909f098242dc23480b7212a254439c9480816f024c26a84d7213e05246e4811b1e6603747528403011a33ac05b86b3115502de01b9065016e05640c694ad1c610376049814919d616b2049c163216e044406e814b03ba38c40498ea50a8e42540798dc92956429a079c0dd0222058c0a581dd012606dc752409382b63ccc0818e310126577485b8dc903fa03cc954897502fa153c3ad949d0e821454a5240f39f6617c206ec1111e6642dc0ad80dd01e6042a06ecdc9005e38c406e94a508ca11c460b40dd9b9238c406e873c82b706fc85940b7a0ca093405b8fcc827f20646e240b7a0ca33ac123825104aa3fe481480b7217104960dd90b2823706a485940c584be046a05bd37b005e1602018c41b0f7a522c131803104121584670948c814704945bf408f884a18642fb85950f8a1f844cb82af1119007e00f80b30aa2007c047813f0c5a10bc05183ed015e0694a8f80b70b71028e1028551003e0494047813f0b0a350410c8603093e13d40628af115a6361c2fc84432c0a20bc25f926502ea1e9408e81f5014603040e540c58c06127c2a88543018a2e941c2824f0d4e03045e485a502b508662a88d4109ea2a5c5288a7d075617e413883852d9e164a102c551003e023c09f84e3034b18b421786030906218405786811816190c92696c9031706fc3aa413f811e007c2c281250aa2350400f813f03161b745b2418b803e049409f86e3024a127c00f88170fbe499c54b80b328ce2bc209fc49f105248e409f917702be02cca338ab882bf59a4414413f902e29aa090c12109d612ea047c13f003e009404780b315dd023e0598af10be6023c09f8551024a007c9cd88310f8a02cc00d819f0b1e04ec30880c102b6244c55c415b980a565a047c13f011e294209fc551024a350409f85f9088634b4414917717b60be2051c0a32d5504fe0128bcb0be62a5c16e85510a8604fc5b2838504e20a6c16796d90f12139c447413f885212442e5412584b6023c5638a75018b1a4c2fc82dd070a58ca047c0b3003f023c00f8ac72c5e287a00fc01f018a04fc213802504ee0dd4acd83c50fb604943d68e3f117618145e5413f803e062c1ba8277004a0314213815b0b1e1544176914b02ea063ca9387db024a38fc5b28605012e223c5e5401f818a007c012808f15e2056c47088e502bd04962a887dd10662052062c08f155258bc500408f82b6007c34980c50aa60494414808f004a110c59c408f824a20a43e187a702b603142aa801f0432154c01d82dd0d261544213881504b6127c98a813f096e11240748413034a1c8c9479471015a023ca5e41a5804a271a092d5a1003d03161388551018a127c02d812510520812092c0c5093e016c2fd842712ce25ac25284a3003e0b7434985430d9a45dc390825b088a110c1b0882f02f21de44cf830502b204943a1871505761caa062c01f05ba1a4c2a186cd034a031439641a58aa21fb441481a52636081640a825a834b1e0c0fb40c5803e0b748bb80c5034a0d6a062c15b0a861b3421385fb0e4215cc10280c504b700945c542058bf61b342a184270e42184c00f923905ba056c2c786930aa2205427f8d2d106220bc0bb81791a6a1de498d855f060a0c044b58b85077e056409285890e8608c41028714834b0d5c60e415f878a17ec213869308864714418882f1a6a1eb43d2931b089e4d4c09f8219011a104407492ae82b7057c00f815b004a006c59c415f82b6007c349842702be124c0d2415f82b6007c012801b1715056e00f869302b6016c2fd80251716110c4149177143e519cb178ac682b7056c59b825b09c613940af8b1a83ef009459c415f803e057c34984f51402009459c851d0bf2110c4d1883110522c0469a92390c5a0b0c69d9145215e351c0fb8215084615d414482752c21096e0ad8b3702be245c48d849f003e1a4c0128b390bf24fe437194fb1826452436d882f0432) (ReplayFast.packedGroup 6 0xcac1174099876a0692038c02514fa2b4c5cc886f1749017e07392ae80071b5400188fd001600b617795f103220ebc283849880572494b08400386a212b4005800d095e121c35686d502d2129c40d86850d721adc1a0802b0382140c0da851703920a74016870f00be1bfc1428e3b07aa00941c18341026222c4195883504261c7c03883a107460224001824b08160262001c537057614e40018a34813310340758d2f187a46ec39987530f3e02b4a3d84d31ad1017ea1181e900ae0af40678525070a2782016c39501f900ae256800b001a12bc24386ad0daa05a425386850d721adc1d7802b065608f403185a9005a09440128713100606f49349610805b1b54253881b0d721c3ca118c39005a4a7ca23402d88c2017a015c6d510361ae435b833f042608941ca82990e1e1bfcaa285d5087210cc6d2952100bd009e27288d4801b0dd4005c00b00560034013816d2aee49a407b8126804f003435c8362801b1ab435c800d0a9a06a43aa400d80560d3c1a8800b0d5a1adc006856d0a2e1ae425384ad045206fc01394d92b9e1e6431781a4804f49a4093400d8d6e1ab4005802b001a1b540b4802729b206241c98098804f1ae428b94b727e21b5412380270682206c078400d8a2e06a42a795f9043e15ac03f925d2325002e01280270e261b54356800d048e009c35c86b70682002c28288fd113a0c9c45581352786130c0c480ce80171b54356800d0d062bd435686b9001a062436a86b729e60ebc434820b2a8a228c40d800b06c6464c433807f19ea33941fa818c801b0034015c025004e1c4a006c02d2aba143c0c086b70bc2143401582070b1236942578af50d0a483435c9273065a0e4c261800b001a424c509409985f607ba016c025004e1c4c12386ad0d721adc04c86ff2b9e009438986ff031600b49ac84af15ea072c433941e805b098436a80a50332514c749802d15ea072a052c32d26a2153c36a8341014a00b4289877d0066081caa28c3901e3130c067ca2313ca534c4e840a58daa140c33d4099804a009c38986d50d5a508c38485d30bc61784091802d15ea0264a2c828d05650266152939d0209009e0528027087a12b4a7040278d720294a7380990c9a192c1a886d50d5a1adc013850111fa033c257803301e21ddc2ea84390a12140c1b180e303a60a3438094f5034903c604c80270daa14040b088fc804f193432586d5004e10fc24385d4814b0264326864b0e1e1ab435c935501e2029412881d0814b0bb432b93e906d212b405240f1a6aa1b5433d83630a0614142ea827d0729026611f82a90d6e026444d850f037e21ca04cc6b905521ab435b886d06a20d8c2a6899b038a026407883f701ad0beea2c81ca8553062411fc6b706a208a407b887284531ae43aa41d1a11a2afc84741c5895e1414b444161895e121a07ec25100ad013e1ca8e9c80270d34009837b25f900ae1dc84af0551004e1a2831504460d34172869b05f624f400981bb038a00ac361864f0f76079407e85e5067500ae00981c5069a0d1418a891f05f6088c30285470d6a21cc325802b0daa13a445f402b804a042428e81f11031004e1a68345062a247c49e82fb0e1e08a430282e5068e151c66984f30d6a34344818be702c2004c14680d318125b6c3f481d08027240c1a2822319a608a43028637016a226c015862d0066035c11f804f16be204c8049129002644121a3c34d068a0c5448f893d05f61c3c172869b0d860d8c2da88050f7607f49fd957c868b0d341bd858c86870094520424d849a3a7a18dd62b10621f142ca85f50a4212449fc8d9d0cd6233a036c025148901ae1c283a0808f011c035853500d90c6600f8a8c86234e7462643058c660fba181d3450bba1cfa180c76320990bce42591dc84bf1edc12f8e3508e2431a170d1590e360a6c33186de85bf1b5434d847b0efe4f3206ac17501a901de365913f258a1cb2025c04b00ed0b46517852f148900b601680270d0601c2032c6a700c90896112800b0cf24eca070d5b501c10b161bd8068803b4b7c00e42b58066073c5f1400fa9e6003a159c2b505650afe1c296d68547178c0918c9505450af67d090d10732447483e86b91f4243441cc907d057a39240fc839b208e429488e82bf1e763af4132910f08ae07243748ddb058a147408184f526cd0b16695844111ce217425a845521d50afe35c81c708ad0af606181ef1f4243441cc907d057e0d3415e42bfa1a23e841cc835120f90af67d090d1073241f41cd904704ca0afc03f8ded07320e6c01281e702620af41c2820313d90afe16c8ded256a09461c48250857714e429b863b224901ae0358f64815711ec05542b79fca147c3ea42af95ba148455c42ad95b6148455b42a9887e00ca153d4eb01650a5e14b914a853f303429b85331cdd0a5660d8f1a83870d54097893683730edc1d98420836f1eec32c403b806e00e401d8d79120a0724752403b837200dc0e1803b1b5606dc1458068837306e40e1c1c300d106e601b803b007a375c6d58bf306222bd42b385ee836f00dc1d681b71b8206e41ce8d9a837306e403441b7875a070c0db8bd2852717f4496425383ce53fa070c5f508521864290894909222234b42847708e614ec29f825301c2101c20e42898e1e3a6a143c49d10160f7c27287b484df20bc41e921484d31f0c3d2913f105e))))) (q (q (q (ReplayFast.packedGroup 6 0x2784431885f05660d9450880b1256a28321ebc68d14050d961eb82b2828f44fcb5a40678de6051c1b282ff105244fcb5a806713410f3e17d83c386ea01a21b2d5ff028d0bfe97b86e3142e4b3c45894af139d051e0a3883b0e360f0c97b89e3008a11ec1404147828e0d94379806705fd051e1c4921f2c8a051c97b882922ee0f3c1ebc38b13c10f3e8af896f02ea04ec899847b13ad051e50c814714050f0e38d92f713c6273c1c3889886cb0d4c140843b1456488497b43538a460e3c022883b2de90bfe379825103860e2c4f341c3871e1b9a0d7ca230a3e28b20d5c7df106a12e20c7c1f9092e14fa084c1752379003630181c30dae20641a6930b123e00349dc846b06ca04246928458801b1b5c40c818f035e06ac17f800d013a5622092c2d71581002613b94e906e206cc0d7816919c224dc0928611273a0d4c2f0800928210abe2fc82cf2826139c09d409381260aba055c6d5127a02aa1ddc19302d10ee632f85bc871718941c5882d105252ca1dbc89910764d3492f915c8767148c293827c871709c41c586250ded0e3e3eb871b097109ee56c82dd1505007600e8e88847b0e3c98440fd93be0ee41d98aa901fa08f425388d10a522a6211ec0fd07660eec55440fd81fa0ecc55483b904f62a941db86a50d4604ac09d94e7239a085c00b83f1047a01a426383bf8d561d4207ec3b501f90ede07e83b315520edc37a883b0e361b7a1ddc52702550ee61d98aa9153e148c54f805b01fa0ecc3c08aa8876f0ecc3128aa884f7016c1d98aa901fa0edc13d812a876f03f434683b3155217d41db8a9912de156409d43b781fa1a341d98aa92c5620cc38e8829247257b454f89df29ce138cb1e43b58d1a016a1d9c9df075f0ebc54f845f025603f495a8aa529b22a643c6805a875f0ebc95a8aa4875f03f42fa805b12262a64a6c89de845b1b0c00186bc84470ebc543828106f60ebc54381d125ee20c41a68d3525da247c10a83af150e074434683b3045a088c5d685f926b6157c59283bd0182021c60f43b3875e2a1c162c2fb05890ebe8ea83ae87631a642d786c2875f2b74a3381d10d1e532a1d3c01305f50b9e00b82e722450e861c1867e873f18dc17d806885cf4464299912a8207040c39395628433139461141a18d0e0b9c0d0879b04310b460608168801b116c1e7800880070d340068002804b00941684205804a0812156c025055908660128218821700940854131804a04c21c0c0250c89031e01280c686ff00944b94379804a24ca1b4c02516b90426012810886c30094b30435f804a54aa1a4c02521410d1e0128cd0868b00944264331804a3182196c02511950c56012888a8623009444342fb804a1c4a166c02517850afe0128a24857b009455b42bb804a2d22159c025141d0ac60128a688553009456842a5804a293a14fc02511b90a7601288d8853300945174293804a2b6a13ec025172109860128bb084ab0094549424b804a2872123c02513dd09160128a3c847f00945ce422f804a2e92112c02515e1087e0128bc8843700945d04213804a2efa105c02516c1081e0128b64840300945e541ed804a2bb20e9c02516a507460128bb8839b00945da41c5804a2f120d2c025152d064601289da831b009453d418b804a2a120c0c025151d05a6012851c82cb009457f4161804a2cd209ac02513fd049e0128b22820b009453040fd804a2a9a07bc025166103c6012891081db00945d540eb804a28da073c02516ad033e0128b2a817b009454540ad804a2e5a052c02515c502660128bba811700945be4089804a2e1a038c0251705017e0128b6c806f0094539402b804a2b12013c025167d002e01289608007000c0c486d5004e23f40058511087a10fc280400b80161adc00180270daa23f401581c10c0a06249ac86d52be2178444d8737066100ae01281892d361c4a013c025000612bc2568487004e0fdc04540278016000c04c80270e1e070435c802b0726015a015d5d703120e0c0f781ed065e05941a78311008e0ac41c2839b1a023d52013c0250016000c04c85030392070425684af090e129c34286b90d5a062436a86b706821c4c30289250056195410a8629187200dc02b8389004a009c5638a75057e2e2a013c385004d00de130899b0186181432a862900c6184c10a95d70daa05a41a08383065a0a7463c80710e76530404483bd04aa0ffc01b802500be241c46580ed23d620fc2ca8997156e2d2459f823714d1017e02f805b0bfa192405e868f1491017e97b868d105e02f43d285fd2d5604aa01bc05f007200dc14f8d7080bf009402f8b4100b62dbc5c582931709017e0128027014a017c3928a7c814b00945b2885114d5017e02384e50a4a091402f8de0804f04ec0138ad280e331e430286550c52184c60c82010e0257e46a980a500e202b409d8ac7004f009c55c40ad8d9e09c40568b4100b62dfc29287b2815b00946a08485152e298c535821b151902962058c79053a02b409d921f108644fc38f80a507420b3438c8d430a4e3034a3d8e6a815b102c13893650dee0e8416691bb0e920294352852706be0d64ab18c0c814b009441487ed02564c445b6931b172d026635686d502d2000c0c4955d01320734a2c899a8133009400181890a1e178435080292aba575c25684a70d721adc0fe95cf02a61c4c3808099065e) (ReplayFast.packedGroup 6 0x8c0ba815f014e0a5c4f640a782be029c01180570d1a1b7c41885950f5a0dbca6c8ab50c4e25e427a805702fe575c3ad83af1a021cd42fe8997084a25a4226415f814e015c346816f13da2b64a6c86df02be2ad20b7c23d014f015c34682fb0dbe01a4414913f014e0dd456c8aef0a4605ba053c0570d1a1b7c414913f12f20f3c0b7402380ae1a340118979014e0bec36f8069105244fc1ba816fad6a2bba053c0a7004625e402b868d29b20dbc36f88330e3a05bc56791712bae34020b7c36f29b225e40c495df1a023cea053d6df0047015c34681cd093e008cb1781e88047015c0e691c513da27f4458882924724b9c053802302dd07a636f882924724b9c40b8523156a536457741cd95b258bc51641c5872a0b7a0b0c37b1529026e86188288113114405940578686015c1c9816103da026c10082fb00d21f4c1bd825480af026c04481c52122005c86c81c100ad07160b0838503d90586b1783428137026c0e681610a42082a0b0c1e904020d8404dc3430112129c0c4969b0112026c25388d10416577c0b0848b0565026e044845f0112129c100852911a2082a044c089042607a41004089811205d410d820b038a0804298809b0cb6073204dc09b032602220e2c23d0137082c0448175043607b41a1809b039a14ac21494090fb21f7c3ee926710820714100820f28ce0952107c393043619d4268825e838b1a9431183870df9026e0c480898136073410781c50452082c044821b0a4a1a9c14381612bae0d0a114c22904aa086c10781c50d4e151404d81cd04260804a1195cd26b20e0c0f6849b049e0222114c20f01360734109820103d2086c33a808909ca126c172869b038a1b4c105852505e6187c1ef88230462163c1a689b713d608b419d83930669083e10982010c5e573c1a1409b842608041a1820f03da5364105809b04aa519c3c587dd0451026e109820129b2082c1c9821b0a3e12849e694db026608c404d825f8ed60712114d5b50111084e1a1821b0d4a149c1c486f9107a1e94b1781ed0452073436a95d70112058411b90bb04aa4bac1094229ac5e07b410d8389072e058437982fb0436149c3e9825506f60c8449e92f1136e18e466985aa841f2a8c1a141e9a9b20d0a04dc3df0c3e026a053c979014d00763849423003a07a4ad9826883d3508c384801d0e0a1d5435c876b1a9e1da410792b11b8607a406093ba841f097c1cc85d71f010076a2c801d01ea3a22089c11329b207bc3b5945918122baa089cddd0e12044c10789ed04e218cc13486130ed628ec2a286f300da08a41c288312122236c05394c513f908a6379806d0c5622a2107c709041e08a4382420f8c6609a42488d4e83e3302c8d6845c837b05ac686408d97fa0cf4046877e8337124c248816483331a64085402d8d0a00b20b7c20f148503ee1d08cf6813b20945e34031813a2ffc35c8030813b1ae404e8031802e00c204ec09d0336066407d86b90d7605bc6698fb31bc600c40e082d921b632745fd419b8d7236f420d81bd006103ee35c86bb0cb203ec1b581f10ba6066a0dec1bd03823ab213fc385071208920f8c6bb0d72196407d836b0f2a02740cc81f116be05a489541f18d761ae44b1818900d20704287409da53e1acc35d816f069a36f48c1841b1f660304308809d03e211740e08435086254fc28083231992045419f41998d721c140b7c6b90062005c66986b90062005c0de86bb04fe06640b781f503fe07047d98383068201bc686841b013a145419583931d5a162c580873115f509fe13f816f0d760fa498084f284ff066435c86b30062005c13f84530be109fe03f832508fe177c6c9419b96f64e720a6cdc3029a1382036c03f00d904fe1b880b2821f17f44fd874c807f043c95a835f007e1f141a1861b2caa04d409f8269092216ec2c792d50166043c01f87c5256a0d7c1a1813f04d212442dd858f25aa186cb2a81350d3218248a791c1048e04c4030834104621b0caa28c07048a370c2bb9096827f4ad41af803f0f8a0d0c30d9655026a4704319842f0046091c915850a8033182434c9383229e09fc14283cb0032121a087d2b506be00fc3e291c10686186c07585f3033e18fc32082450b1e55141188061048e5954248813e807f043c123878928ce064495a8343007e19d424d824b070a0d7c3e3879723c60a6c0fa85390cc612ec08e930b0eba301c1458046821f4ad41a1803f092209a42498023026900fe11e810f0f120c3c14c8247256a0d0c30d803f28ce0644125834d05ca0decaca858d01d60854348819a861f091c95a83430c360f8415f80050a4a09a4319942307060d7ca3381912b12163c18785ba87c311ec1ee410f821e08f4123413f826a008c134410f8fce043c15f91710495043e087813f05321f6c3c4824b093e56d427c8269084618cca338191026e19d21eed4670321043e09f829904e24ad41a1861b026a0d7c087413f8fce1e2429d84e30da6092c27282bf094e4d449f8813f070a519ca018191296e1a6c48c8b5487af13d4290816922290f0631b82b385f64472134c26907822842134c2b304d2280cb4b882900ce2e7c0a343c1847a0d92134c2b3141a09a403392b5142109a65068a051406127427292b514221a945cf83d7056609bc3e584cb07b209a4b5583bd0ad2240c50483c114150f5e1eb82b286cb)) (q (ReplayFast.packedGroup 6 0x1b60128b4310621f148e085f52b760124249929f10b5013ead1939a807f0e2c012402d804a1a344c1402581d60d5c01f839501d602ac0c8804f004a00b41a0800300da0484386813505960afc1a185b280db00b41a080eb06ae02ac098402d8156064403680eb070e013c016813f026a0afc00b818f20e21b047eb82fd0f3a02dc757413581560644036813501d504fe07580ab032201b409f824b046e0afc1ac87d30d4614a4122925304d104fe09080eb009e02ac0c8806d0f8204fa090c0eb01560644036820b048a02363518358805b02ac02780250daa00b412e833717fa023419e86852716063c404816f06cd00b602780250daa04840c78023101200b419c41218d3201b40758387009e009436a83db011a048435f40ab86f6013e0758357004a00fc1028191069a02ac027420581d601a4036818f0fa60d6429385290d460afc13482870489063e01f820e827f0afc09ac2370495048618f824481d7091caff802580da0a64012824705da092c1ba80c984ee49d41be836c804b009414c806d070e089c3ee87c901920dec1b8930b01d6092c08e8691093e56d42ff84bd04d204d41de80c105e5032603683470fa60642012c025026a063c14c80c9048e0bb4125914b02ea549c3ee88410fb61f142fb806d0712547456b935f0b1e09a498086a8819301b401281350bee0a642138312804b01b430b803f05321b2c0648121027e09a401296ad107e20ec3eb9159040a091c13894671072064419080ea840b0a64125849f07a104fe0908611031e01b410282470dae09dc8d08245091e04fc0754205840a25bc122420580da123c90f80eb1076456419083dc824301b41c183872612091a064c06d071201b430b8347007e48dc41f87c523820a6411387c9041e10b421485c10b9e0c5418882eb05825474add8e870492163c24b8495019226dc39f824b032230f424f8120831f0a6403682bf0dde09a41d885cf0b82171c21384b32c4604d441f883b238245641fb803f05320afc250806d0d4a08148fe880d0fc61bbc1888051031e0bac1c4951d2b763474743841106050fde03681c500261f340c88247070e1fea1d8c2bf05322b9c03640098c6e002200ec6370039008e1d880228343068401140ef81de008a092c1250045003600680228027004c01143f5983e008a0dbc1b7004505f60be802282b7056c01142898512008a129c25300450fce2cf8022829f053c01141318c6e04c21f8c9530045015602a80228023004401143ef87f2008a1f6d6bb00450dfe31b837e86f318dc1bc42f585ea008a02bc05700450f1e1e3802287d7103c01143e39382008a1f0c7cf00450f3e2b8802283cb079401143c990e6008a1dcc86d00450ede380802285570aac01143af87ee008a1d0c3ed00450e66b2d8022816b02d40114371a95e008a0f3c1e700450dbe2dc8022821b0434011436b903e008a1b2cacd00450d86430802286970d2c011435f88f2008a02cc05900450d0e329802280830104011433f92c6008a19ac3eb00450cae3dd8022864b240c0114323a492008a187ce7300450c162cd8022817302e401142fb918e008a17cc46f00450bceb39802285d718dc1af42df8eee008a16cd2b500450b5e376802285ab1ac401142c58792008a159d3ff00450a8e9428022852f4adc011428f8c6e4c5a143cc2500450a164c6802284f715a4011425f8f2a008a10bc2170045095640e8022849f19cc01142299ba2008a10dc5a10045084e2d78022841f18dc17d420b8b4a008a104c70f00450806327802283db193401141e98c96008a0e6c647004507163168022838718ac01141af8c0a008a0bfc603004505be2db802282bf16d4011412d85ae008a089c2d5004502ce32880228123196401140898a46070a004c08906ea02cc0608df30d0e0c849ce80090121034e0b496ec814f1b4c18240778a4a04b202bc28f1001008e08980a70046015c03b94d9167a1484adb8ac30356499c1c980d3070a4242069c02306f6519c53840a78226008c5c480a72c5e2b0a03bc02300ee034c50d84a70046015c22f8b8908f658bc5388ac3070e23441db8529167901de03b80d380460a0203bc07700462e240698a1a8227008c50d40778de60bec0118b6b00ae01a4089819d00ed044e034837500462dac3798057158622240e28a7080ef2b0c4448556808b09bc3648077254220a41dc4023808a015c01182ff105245dca3389d902be044c1ab9239053619bc23d8a2d102e0d941a68675095212ac16d86d3105e1e941bd84872b2a4c2c1828a35023a25fc4fe411382be015c02282ff105245dc41787cb0f4a008c3468a23265a047408981618536519c33484c88227288c3698357035e14941b2863308723a6caa89467000605d44ec82eb050a1d72022c02300ae044c0b7804507162eda022c16f0046015c34686df105245dc17d805700d20114a33816082df05bc02b92f7105245dc41787cb0f4a5364089802306ae1a3414d94670cd209ec0d38b8f04121ffa0b7c05725ee20a48bb9239105e1f2c3d2839329b2008c346849f102e0a6ca33866914ce2be42318b468227057c069d4d92bba0e4cae7925d000617840c482c70a1e0cdc2f1876b02de044c8d381bf01a505be3b581c103920a8c0f7415f858a015c34686df0046029c414917705f1029e1c580568047) (q (ReplayFast.packedGroup 6 0x536400287090c26005415e80a7070a433200ac005007e0054154403f884a1dac2fb803f047e15142e5403f8a4a349c86886cf084a17dc13884750ba21ee40d64015a9b20af401584e52c9d003e004800f007e00341c9876b06ee005201fc00f033600340048333034e117c0c583d70561005614f829d05260ab4119400d801201b400681f705b201b400681f7002a04acadb80fd059e186c01f810505ba384402dc11f099d00fe036800d03ee53640cd8165002a04ac3ac83d7024d0056006806d03ee005400494d902ca14940cd84c1000a443c272805a802b003403682d903ed003600480f700da003448d891701620d5c60e8015098221440098a62802b0054064882922ee04ac1ab806d001a3074aa8885102ea298c3068168802b04ac004806d001a016cafd8b2525ee20a491c95b5160245dc41891c106ae245c48d814912de15045998c1d059209c4024829b10a218840bc817704f60b8c5318b2d069a19b421584f7002a42bc78a8753002e01e409c400d85b2002411e94d9001a186401f80e900b61a341678d8e807f08f407e83b52c5620c48e0805b007e0122036c00900da0e346f1806c808b1a34352849d0a4e0112036c0fd071601b2064d2f700b501b603682ed2bfa0322036c6f3019e083c167806d020a03f43e98119073e149c65580070255033e067800881930dd409380c900b5033e06780f7ac5e03f2067c0cf025601b4082823700b5033e03681052c5e03f406786a301ee0a1c0b281378a521f4a067d62f01fa01b41ac810480db0d34172837b21920ba4985891f019e047402d869100da049c064849f01fa0e1c00482270fba1f2425e83bd0a4657b40b282c3093e04dc27c86a50d46108c09582b501ed04de24f94bb23fa05943e1932d0256052416187ea80db0dec379806d00d104d6105822c8263079c1e440df8bd609e413a80de82430d3434d86c302130d34172801305d2079494c4103841e21dc9cb40f1867e0562075d625001103a694f800f05b2124c2488165047a0032070c49300b503562f685db2c42242a066c18d07be060205bd49d062e5612055c71b071e4bdc14040a7804e139415d409b8922186444685bb0b82163cb61847280cf03340f5406383120022028c1af0565013e1e383ea807f03c43fe88fe805b09dca838008804b022c0158765006d006e0c4816880330eac14a400fa9b20022006c0fd11d223b40584009807e006c004800d00a22792006d5ff0031002600d8019001e0024016800d004a00fc4f88a1f144e4bdc272882f0f4a5aac1de819304f628e494a94c51401006e00c800f004a00fc03395ff13e100660078009005a0034012803f05fe20bc3d2801b13e2287c11180190dae09ec1de96ab144e0bb4090401b804a0bfc414913f001e019c51096b48033003c00480e90445003e16c800d801a08f4107806906ea003601285f5001200fc4e5868f001a27c430b88f30135003601f80250012272c9cd88310f8a186c167965501fa17d44468269085e18cc00d858f0da6029c136801913d2067c157813b07061daa004c025001a00fc004880f0e36013a004c03f001a0d3405b89f10da6009405585f50d3600244f4861b059e547444696550b1e09a407e9589270a100400280630f7d002601286e3015617d4a8e819f0b1e5624055803f001a02dc4f888330e3a20a491c88310f8a165442a885900120094002800f2c6e03844f340b7807e003406a89e50d4a1bcc055802513c61a341288670815700fc00682d913e20094028809b80ce2792028c09b004a00fc027d2f713c500361b98009001a42bc85185371efd00360d194e880130034aa98025001a002411e869b06e601a417f8067143e083c23588290446127c0ba81a124721e8c27d400d8012003401f80250cea11ec24d89e705fe05a44149239102e09a41c08633026d003601f802500ce27c2004c0ab009e0bdc01f8025001227944f3838f0fca014417f89e3105e20a434687a524724cb4a2187f1085a040a004c37300d205a4004820f001902ae027851701560eeca7440ab804a0bfc419871d105e1e9401f89e501fa278c346917121765aac24989e900ab0ef413d404f809e00fc28b8a212da600260048054809f05a401f80252aa6279407e89e305fe1a34272882f252a1e944f495cb2d5500fe05780b70212083c0278025007e28c40558121074e28844ee81ab05ba03aa055c02505b60b9405589dc8243009417f8a1f1052127c91c881704d20bd409080e9076e1722090c2f5004a20641b881cf147209d45e882d7140104260278025021221c443a80b1041202da084c0b7009e042409082e5004a0dec85781ab24ce0e1414d909110561bfc134848d05f202e40b44121816e00941c2885110a6213c0908208821314841348633004a123410440b7816e01a41bd810910a6213c114812181620092084c0b70e0a0e0c428802481d7499c14d40b7807e02da06ac067004902de034837b13ba0b7401280ab8e8e4b3a036c47b074d013e012806d009e0b6403682dd004a1a3c1ab80ab298a094408440ab80da00941ab8251071600941c88a0080db009403680ab016e277406a87f5139903564ee8173298a09a40ba8529175d02de0d7802503860c3c14489d504d209c4313868b0dc619b40878829084627348bb851701aa5542055c47b0025) (ReplayFast.packedGroup 6 0x14005820f253e088c0128207059e0eb41479005085e184402d804300fa5044605847e80b700f4002820f25e100f601e801d002a001c002820f059e0eb41479005034a0e7cb6c870d0a961dea01ec01d002a0d5c003803f000a083c94f82cf075a0a3c80285f3059a0c840d2839f0e1a152c1a080790d8100961ab803f092256d429085970fb61f7c91c84e30f8a499c3f180790a7e1af42c7966f0b76170c2f9839b0ff60b3419081a4800f0054002820f001600741c38025000e0d14b51883f107634d43eb9159007a56d402d85c30bee17cc3fd800d01da0c840c5405b801600541c38025003a001c1a296a310761f5c002820f107e34d401e95b50f8a0dfc446403d868a0e1c0e985ff03c600342e0800f05620dec19080e725da26dc10a89a4800f001402d800703820e7a003c03d085e03043088025002a0014107800b003a11741de808b06f601d4003885680eb0e1c1d980612d46139441e883b0f4a1f2c8ac816100e9022e002839e80c30ecc3e9818c80b7574c01ec025000a083c006816909264462012c015001600740c4802522be575c00687290586090c199818d06f60a82012c01d001600540128005041e4a7c006819b0bee1ca469882bb2c4a108c2e54025802a0e1c3678005041e14a471b8025107d00ee94f800c804b14a494f8491001a34c40474015ac5e001410782cf0c360074005822504fe00540f18293253e009400684392caa095c15e4015884600941498429002900960c4929f1b52003439482a8802b173c2138523001a4bfc060883f23822fdc1108de8800b002c00e823d002a5364aeb8005057a0a4c30c8429055a1244ada82190fb648e415485950fc611dc08f853e800b002c00e823d002a575c0128491000a0b3c01e80ed0be60ca401d818a807b124430c95b5085214840ca87db0be647042ca87c500c211cc2dd809b0aee0262002c025003a08f400a800b06421a6411582cf0922186411e80152bae00140c595b5085214843ed91c10b2a1f1403084730b76026c2bb8180800b1244a33870d0f120d043e285bb0b1e1b0c1358004804b0074a6c837900760e1430d94d9047a005406082b105ba046426781f5018608841c995b3000a029c6e6400f8b8e173c16e838706120d6a005c00f003a00dc01e80270c32016c02f962f00561b3c16e80b104b600fcaeb8005050210a400586a700e2519c13888a70f1220e41a0876d0115002e013803700b6017c01580b1007e096caeb828108520d240028525006e00ac16e84910c32002c1679467114e04643c48787068205740fc91c10b2a1f14012876d00c211cc2dd8071046a1d9a058c2dd0a4a0c3202dc05b2c5e00aa02dc61905ba04dc12d82cf00b6046201ed4d9041e007412d800f006e00f4058802b05ba4d74351896f00e102c6a6c825b054e53f41c4800d02a20a0201ec05f29b2096c30b857d107645643eb8527007a0a047f2800d054e519c015403da53e038488e400f803a003c01394d901ed003e232801d29d600f4140929f08f6066c007803f065a0f0201ec01d29d600ac214803b04b60e1cb56883f069a0b94a75802b2b2a022c2a185f32c9500ee1bd8393069a4bb40818704803b033c00e803d0076088a01ec0b1007a58ac414913f0f0902c601e85f50cc24f7434680cf050100f6067803b007a02c400e839f019e00ec11185f507122f5c9118375009225bc064c649283102c6067803b2c5e1372024c649027500f63468280807700742fa820f073e00ec37088310f8a02c41678eed06f60eb42c7828b007a011e1c48088807b007c2d48ae480770074107803b0bea1b8441891c1009100e63cc8856803b573c01e800d059e00740608613040616742c793bb275e07040da8393180e536401c81ef0516401407a938507a6035a01cc3010382011a00ec2cf003a00f400685f50eaa07d437088350e3e0e941d4838306821c2430d85e30b3a163c3618bfd02461fba00ec5f50dc220c43e295bb0bea033c03486e1106a1c7c00286d30072044435586b90d6a00f4006823d0922032416580c101d20e940fa8537003a072c1398dc7013e182a074c3830ed61c2418e8c00819317d437088350e3e36d45a78537061606fc16783a507063a24384403d8926032201cc0c901d20c842fa86e110621f14a6c823d019e00e44f98eed0b1e00f409d941315aa0c6c558403d86f60304308818706421a6c369862f0b0e5514605864308ba33848d38087200a1e641394039864217d4370882922ee20bc3d288312382012414d8039007a34b43378663097a253a064c5f5019103de1bd839e81d3124c00640cfa53e003424980cf073e083c0c484f501d20b4c88c81c9038e31a2074c61b0405033e2fa80e901931ec437040b1847a083c1e1407780ee01b4117803f001a096c272849d0012234433b822d0b1e084c41382cc80ef08bc058822f001a07447f292390fc61f7c933851f0a7a07d403b816906f60d8a03bc22528ce0692036c00d040e08bc03684e3007e032412d8077236e087c14b82cc8193081c271803f0d56003412d8077236e087c17d82cc80db08bc103800d091600fc12d84e5236e01b403b82cd043e086c34c822c8163139412d40798d360662036c00d056e074201fc015073e00540068493044a17dc1bd832903490056004800f801e0034a6c819b0726)))) (q (q (ReplayFast.packedGroup 6 0x166004802f800a0b941a6929901be00ba02ac009000a0d341728015013e4a6406f81af005f0dec09291a70fe6048200cc0092c5e027200ac097002a001427284c10d121a543488091018e0d340118021013200bc032809a802b001404b851f09ca130402a801519a63ecc03c8021013210a403280cb01360474192802f1dba00640764055800a025c28f84e500b200348b390df00aa031a02cc05906f6001402c84e5012e03b413d804104260ef42df80990516043202cc0970a3e1394855404f8d161a3c03e40318c922aea012c0ef016100060fe81fb03ea06fc0e081a9037600b400081df03c205a4018800504aa039c049930b00b21e4c002832b07060e8c1d283410596013c01283b909c202a411c81ce80b345641709467068a0242018c00102d206fc0e081a90376077c2208dc71e623a848528f03125e1dbc397400182d206fc00281fd03f6000412a836105e60774605841501b60102000c001002600140bf81bb035206fc0fe81fb128605240f9803103d202bc39b403186560094042834b069e036c4488897029a021c1fa402586561fcc02784de800300140e081bf03fa07ec195800107920014012836105e60f8c1af8414804b02bc002817f002607a439b4001800a07ec0fe832b038206fc1e4800504aa004c0d481f303f607f419580af037607040df8001026207cc00285b1058a065c0a184871db21fba000c0310002038c43581b9096100060b686ad000a02bc2e68001035206fc93481ed03d2000c455867b064e07cc10b8737000a0f8c0b4400181c600140b692690d5a009400080af0b9a0bbc02c82f101a202ec28083e507d90166071800503da07a42e682ef05e20c1424083e5090d00960b68b9b24d100063568005000602bc2e682ef01ce038c1ff81ed03d21adc8909129222a22ac17883271e2a40240aa82490e6e0374729800d09160002009c0590026215a00dc025003501de012807680db00940364079804a01e2079c025074d03c6012822281df009418c4093804a024a076c0250215028e01280a2803f009400f40e9804a05ea073c02516bd03960128a2081c300945c940d9804a382206bc0250661033e01292a8818f009416640c5804a2b4a061c025169502d60128a7c8167009455c40b1804a2a1a053c02504b5027e012822e813b0094112409b804a087a04cc025040d025e01281d0812300940d2408f804a29aa045c02515c901fe0128b9880fb00945464075804a29d202dc025158d014e0128b40805300945b7401380b2002400280130312153c163805b00a60054078832b02ce599c19d80d700520792029c00500a5016e0028cd300a758948e68377067e526c10b401380a6004c669807b00fe001400b8169017e04b47448252802701640048005002613bc00b84f10fe6054c1958145253209646ae401380a60b440094019a5fa0b943af825d0675004e0128b5f00a6001402d808102e2059c0b5908b0026084c1ae4013804a00140098b5f00b23ec400c839d18060eb41458ede80b70cac19f816909e605fc20d845c80b3075c029c009004a014c00296f303f607f4195805900b644ac5cd8b5e80b75bcc00281fb03fa06dc029805b02261fca02dc0251275016648a80310ac9014e00281890a1e17642f082a32de60aac19f82670f3101361de83c508c20032025c49b2d7a48642c7882f1ac2561201ec0050022002201ac1af038a0a1412f832b02b500be10d805923860f3a010c00500120084008c189002100860048005038a0054016804302d200d40d780b509e636f40b5803d04f6010406c9541296e00840178241013e0e6201ec035000a07140d780b51b7a00240218169001a00b400a95c1000a009413f80130216052c1e285ff01d900d60028035051a0104148828300120b0c0d7802d004a09fc0218169001a334c7d981c5002a004c085803d009609340de81110bd211f2025c5ff031500f60b481c504be093c05984f31b7a1754357816b086e36b4280803c806b0024021802d000a00940e28015035e0b0c13f804b082e0fa4151847d0d5617a421b85010b9a045401a950e809705a402595c119a600542798dbd02d607546d6837b05160134a41805304160fba029c1830586025c1f7404da17e368c063404b84f6010410992d50836031414585a6808700141b7804304f601042d88547018a0132019c2c30516012c019404d800a010412a80d107c20304145804b8306072a021c42f000a05fc0e283612dc603040f8403f84aa0b5413180fa802b1ae400a403d80a6173200dc0bd01ce02940568aab0599005600d803d006205c400280150d760fcc048801b19a634fc1ff82651a1a0cfc01f83f5001a05a45ec8043038e13d414589a90e06012c197804d00b626bc0ab80ff1b56111c7f0404b93521c0c6c4805b135e26cca3d81010ea6012c6d593671e49016e79b8eb7275a375a021c005049e00c40e580f302f900f60e480688037001435d8091067e00fc12786b3002a05c401880ef001a3ab407c8d8b069a039200ac03f000a05c435d8091067e0994012803d03660fd4669801b001a343404e8014807f05c4a5a403d800a1aec19f80ef001a3ab40d88068804b001416c401d835e02ca00ad0f91bd2111c88e4005800a0022005c6990d85001e1a287d2800b007400a8357000e00fc01e83210d36) (ReplayFast.packedGroup 6 0xbe017800b0dca00ce0a38828805f018c005935900120cb40ce838b155900a6294852726b22d12012c3c50095006e00284ad002a0004001800b016e006c19292f7105244fc92b813b172a222454440238daa0b1c2a794c507aa004c41b4017800a12b433b8003038a10e40109585002e0c1c23e401f857a0aec11b82b0803b3044b22883f10761eb438d9677243202b200bc00502690056079800080270014109827b095a5504ac2400b8002002c079801d0016005400b92f7105245dc41787a50d1a004c00f96ab00120674026807b00f9007e00b800b003a02d400f95ff0189007ead38014802700140008003002a4bdc4149177105e1e94346827b0d32008c1de84e32d5612dc05a849b0cae004a00ec0050016000400a801725ee20d438f882f0f4a1a3402780f1005a00a40e2802f2b12007c012827b00460ef41a096ab003a0b2c1f84025802a4bdc4149177105e1f2c3d2868d00fe022c06c8024805f001400b800b01e20024016802901c2005497b882f0f4a1a342718043096e00341de83c5133209ec03f4029802a160c97b882922ee20bc3e587a50d1a030c05980cf004b0584996400b801200140168025005203c40008017002a1a3497b882f0f4a013c24f802f003e160c41491770ef200d413d8041077a085425b84e300160d0467c8033016500d6b17807a805f1a6c1a695890f82138caaa92fc804b001400a8017005203c42c18001009e06bc0048149005e0094047827b0d3208ac9da81c505861d5c4c88540805300040048019a9ce06241df4017802e01d4016805b030a005200bc005002e00a40d78058802f00140048019002a005c347819d0022016c029929f021e003200cc005002e0bdc00484c1002a000402780f11332028c967800d0b6220a491c968500a60434021801903cd005e260800101e601d2009d467018900060098009000a00440028001005a002401e8013006a07141b28017008600342fe9311106220a43fc913f007226dc2c7820b0912012201cc005071202240288054806b00140e2836525e20e2401a808906a2015410586c4802f0024034801705ce00e40b4403d802600f4002800100d2005c0e280f10012010c006899900ca0d9403f40658dc620a491c8bd101d100f600280190069007603580c48003004c00281c5003a0014004815f02de1e64032800109c600f40694065801200042718039800a05fc009832304be05bc01c403f802a09841b4807080030024000803d002a004c01f962f12de020c29180648107001489384f1006900fe01f8079000200f400a83b321ba00541c68061055102063e9803680bb1f4c0c5400f802a078c2e2800f0561015e00a82bd05261714015403f802a0e24002803d002600fc006842f038a005429386a500021be441e883b0f96456402b84a109960f6423e4057800a062c12782d704da09dc3fd8292807f00f400a8079072e00040c5802d052608dc14040018002004c002824f06f600d401f8355123e015c6ae40018012004c01e8001002a1194040808321b6076c0ef81e11e8244ac78b8e570a4e59b402e82b8810700541c1838725a60a4a040c523225500f601e801280f30e2400a4067800a0dec06f8124809f001403c800500ce00540788213009e1b7c4149177003e03bc016807ba8ce022a033c00500ce01e61bd8109001101de1c6800880cf0014109820b00ce148c016835300ee060409d800f070e01c60f1807080ef0014105858f039a080435a821300ce00b41a986b700ee0a94052852324ae20fc3fc857b0af20f64016835300120014118852324ae20ec3eb883f0ff201e433782db1d964a64006836105520dac15e40798d26148c92b883d0d46035c5e68095093613641544077800a163c2919257107e20ec8ac821304161adca3380050ff215ec118857907b21a8c05e8aa1001a4d7400482db25320d8406682b080cf0e24016805500cb09840c5808d052501560328055243e1dd42e1883b14fe1fdc56a4065974e17e402440558d461874a6f8775266900ce00280190066015426d84df07ce0194195806f069e561202ac03300aa01960fe800880ab00cc00c814903fd00ce03b8457000a00640b483a10066084c19594c7017e0bca019c00506c20f9c00c81e70219006600c803302824d42019c01900660034002817f038a0d8412a80af027a1a040508807041a08444504033888205a402a8456803302040418033001a019403387990031019e019806502d2115a032c00501061b5421c800911a219dc342822d0416364c1f6403f86aa04bc3af4033800a01ec0e2817f085e00cc36a95d70a2e56bc16f811700820352019c005007e0204032803302fe020c06081f106c100ce00281c5008209ec1f883cb051a0b0c1db83e1025200ca032c00502fe071405c8255015e21741f8403f800a020404181c502da1e640b180e5017200fc1f84055810602043cc80088033005407880e5255a26640144015814e0054aff8065003201540334077887203aa036c8d10011019e010807680cb006400a80552bfe01b202ac005002a0024b12814903120ddca7385ed06960cd43cc80670e0e049200cd29f002b00640028015013e0154076827b001205242a0800500aa03b40208215042609ec048869500f2005404f83cd0182019401187c109e204c2032c3410909)) (q (ReplayFast.packedGroup 4 0xe0098003002200349888829227e17f400596b5005a0322009c011001a000c005801304fa087402f401380220034001800b002653b414040138016000c1d9801102d200342728c110026074c0109120802753b4005401180160e2400880150006039c005808905024bdc0098828802b000c00880e7005a002c3128057246e20f43e5801500c21a9400b917d05021bbc0134017800a01841ec8325007e0f7c3e982b0802744fc97f4011800a05fc06095d5085e07140578361029e302a001c03b2bfe00442fe8003262220a489f800b003600c2008c00300be0054aff800b0a4e000c040802a80070004001800b253e00340088013002e20f400dc6250af9005e176800b0a4e1a943e584cd026601dc19c40138002000c00a929f001a004400b800b1822004c036801e802f002c29386a50d1a17f402292db04de0b6c1c187cb04760ce2009c005002a002c000929f001a00446088527000612b42578013090e0ebc00d801f0d220092008c0050002000c00584410046004c00b868d1f8a0094414913f2d6a14a400480111689005e00080030882008c0098063001602b400e80170575008e00280630002000c014802304f500a6031800b005e00a4056868d00663f12017c063001600bc00e806d0575007600e81d9070e09b415495030011) (q (ReplayFast.packedGroup 3 0x1ba002c00b00260e1c00980090022002c0028345001a001c0078036800f002400880050026001c005400d801600240088005068a01740094005800a004c0008009009e0044001800b050e00340c5808d04c10036002800b0c4a148c91b883f2382005401b85ff001a04349958254802b002c29187d28027001400880090526002c009801100f1004e29182a5053e0a7400182270fba015c143813b00561a8c0f1869525ce041c08d401180160e2c0058009008e00440498aaf0c4602ac41d96b280230014004800b008e292c00181c5050e04ec008800d085e0e24057814f00a9004600583891c79002600480010032) (ReplayFast.packedGroup 0 0x2d000a1a6c001800108f60d3402786c30f8213c4277806700e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34577 : (runProg 6 (evenMask 217) (s34577,get4 s34577 0) p34577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h46 h48 h64 h78 h86 h87 h91 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R (R Z7620 u104 104) u111 111),(R u1 Z4 1)⟩,⟨Z811,(R Z5001 u15 15),Z811,Z811⟩,⟨(R u4 Z1822 4),(R Z6078 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2781 117),Z6932,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4104 u15 15),(R Z7723 u46 46),(R u68 Z171 68)⟩,⟨(R u86 Z1104 86),Z5392,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2026 u104 104),Z6358,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2942 121),Z7093,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4489,(R (R Z7822 u64 64) u104 104),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),Z5662,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2321,(R Z6614 u46 46),Z2321,Z2321⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7253 u30 30) u46 46),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4616,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5779 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2646,Z6756,Z2646,Z2646⟩,⟨Z3586,(R (R Z7450 u30 30) u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7647 u30 30),(R u65 Z25 65)⟩,⟨(R Z890 u22 22),(R Z5021 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1865 u104 104),(R Z6160 u111 111),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6976 u104 104),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4290,(R (R Z7754 u30 30) u104 104),(R u65 Z213 65)⟩,⟨(R u86 Z1124 86),Z5526,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2095 57),(R Z6438 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R Z7134 u30 30) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z456,(R Z4516 u106 106),(R (R Z7843 u46 46) u111 111),Z456⟩,⟨Z1339,Z5683,Z1339,Z1339⟩,⟨(R u48 Z2403 48),(R Z6656 u104 104),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,(R Z7301 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4689,Z651,Z651⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5812,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2693,Z6798,Z2693,Z2693⟩,⟨Z3645,(R (R Z7476 u104 104) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R Z7672 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z5052 u15 15),Z970,Z970⟩,⟨Z1924,Z6236,Z1924,Z1924⟩,⟨(R Z2883 u64 64),(R Z7015 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4384 u106 106),(R Z7773 u111 111),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u23 Z1151 23),(R Z5546 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2189,(R Z6510 u104 104),Z2189,Z2189⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7164 u111 111),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u91 Z529 91),Z4552,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1394,(R Z5716 u106 106),Z1394,Z1394⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6686 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3386,(R (R Z7394 u46 46) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z694 78),Z4719,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1720,Z5859,Z1720,Z1720⟩,⟨(R u53 Z2724 53),(R Z6838 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3692,Z7510,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4078 u15 15),(R (R Z7693 u30 30) u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),Z5361,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,Z6319,Z1975,Z1975⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4417,(R Z7797 u104 104),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),Z5573,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z6556 u30 30) u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7201 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4581 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),Z5748,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2600,Z6724,Z2600,Z2600⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩,⟨⟨Z739,(R Z4968 u15 15),Z739,Z739⟩,⟨Z1787,(R Z6006 u104 104),Z1787,Z1787⟩,⟨(R u117 Z2744 117),(R Z6875 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,(R (R Z7556 u64 64) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3808,(R (R Z7627 u46 46) u111 111),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z5006 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R Z6092 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2785 117),(R Z6940 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z175,(R Z4114 u15 15),(R Z7730 u111 111),Z175⟩,⟨(R u86 Z1110 86),Z5403,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2031,(R Z6377 u104 104),Z2031,Z2031⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z415 65),Z4497,(R Z7830 u111 111),(R u65 Z415 65)⟩,⟨Z1319,(R Z5667 u106 106),Z1319,Z1319⟩,⟨Z2339,(R Z6626 u64 64),Z2339,Z2339⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7264 u64 64),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z629 78),Z4632,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5785 u106 106),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R Z2661 u123 123),(R Z6778 u64 64),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3594,(R Z7455 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R (R Z7651 u30 30) u64 64),(R u65 Z29 65)⟩,⟨(R u86 Z901 86),(R Z5030 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 Z1885 53),Z6174,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2833 117),(R Z6986 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,Z4298,(R (R Z7759 u30 30) u46 46),Z225⟩,⟨(R u86 Z1128 86),Z5531,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2123 121),(R Z6454 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3089 124),(R Z7141 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z467 78),Z4524,(R (R Z7849 u46 46) u111 111),(R u78 Z467 78)⟩,⟨(R u91 Z1370 91),Z5694,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u48 Z2409 48),(R (R Z6662 u104 104) u111 111),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3355,(R Z7337 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z682 78),Z4693,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5824,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2699,Z6804,Z2699,Z2699⟩,⟨Z3672,(R Z7482 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3954,(R Z7676 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z5330 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R Z6278 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2892,(R (R Z7024 u104 104) u111 111),Z2892,Z2892⟩⟩,⟨⟨(R Z303 u15 15),Z4392,(R Z7779 u111 111),(R Z303 u15 15)⟩,⟨(R u23 Z1155 23),Z5551,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2207,(R Z6524 u111 111),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7171 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4558 u106 106),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1422 91),Z5723,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,Z7402,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z698 78),Z4732,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1739,Z5868,Z1739,Z1739⟩,⟨(R u53 Z2729 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3713,Z7520,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4085 u15 15),(R Z7699 u104 104),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),Z5371,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,(R Z6328 u104 104),Z1982,Z1982⟩,⟨(R u57 Z2922 57),Z7071,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4469,(R (R Z7804 u46 46) u104 104),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5579,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2249 48),(R (R Z6566 u30 30) u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3200,(R Z7224 u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z586 68),(R Z4586 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1496,(R Z5755 u106 106),Z1496,Z1496⟩,⟨Z2607,Z6732,Z2607,Z2607⟩,⟨Z3498,(R Z7433 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z748,(R Z4973 u15 15),Z748,Z748⟩,⟨Z1797,(R Z6016 u46 46),Z1797,Z1797⟩,⟨(R u117 Z2749 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3762,(R (R Z7565 u64 64) u111 111),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R Z7639 u46 46),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5011 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R Z6130 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6953 u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4258,(R (R Z7738 u30 30) u111 111),(R u1 Z182 1)⟩,⟨(R u86 Z1116 86),Z5411,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u48 Z2038 48),Z6394,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2954 57),(R Z7117 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4505,(R Z7835 u104 104),(R u65 Z424 65)⟩,⟨Z1328,Z5672,Z1328,Z1328⟩,⟨Z2346,Z6634,Z2346,Z2346⟩,⟨(R u124 Z3301 124),(R (R Z7280 u104 104) u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4646,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1595,Z5794,Z1595,Z1595⟩,⟨Z2667,Z6782,Z2667,Z2667⟩,⟨Z3614,(R Z7460 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R Z7659 u64 64),(R u65 Z33 65)⟩,⟨Z917,(R Z5035 u15 15),Z917,Z917⟩,⟨(R u117 Z1903 117),Z6206,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4312,(R (R Z7764 u30 30) u46 46),(R (R Z253 u14 14) u22 22)⟩,⟨(R u23 Z1134 23),Z5536,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2131 u106 106),(R Z6470 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3093 124),(R Z7146 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4536,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1379 91),Z5700,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R (R Z6669 u64 64) u104 104),Z2418,Z2418⟩,⟨Z3373,(R (R Z7359 u30 30) u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z686 78),Z4702,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1692 65),Z5830,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2706 124),(R Z6825 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3680,(R (R Z7487 u64 64) u111 111),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4058 u15 15),Z7680,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z5339,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),Z6294,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2906 u104 104),(R Z7030 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z322,Z4404,(R (R Z7784 u104 104) u111 111),Z322⟩,⟨(R u32 Z1200 32),Z5557,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2215,(R Z6539 u30 30),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7189,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4566 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5728,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2560,(R Z6702 u111 111),Z2560,Z2560⟩,⟨Z3425,Z7412,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z702 78),(R Z4943 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1761,Z5970,Z1761,Z1761⟩,⟨(R u53 Z2736 53),Z6856,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,(R Z7533 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4089 u15 15),(R Z7704 u64 64),(R u68 Z163 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5378 u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1995,(R Z6336 u46 46),Z1995,Z1995⟩,⟨(R u57 Z2929 57),(R Z7078 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4473 u106 106),(R Z7809 u111 111),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5586,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u124 Z2278 124),(R Z6580 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3209,(R Z7232 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z592 68),Z4592,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1531 86),(R Z5762 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2613,(R Z6742 u104 104),Z2613,Z2613⟩,⟨Z3538,(R Z7440 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R Z756 u111 111),(R Z4978 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1805,(R Z6026 u64 64),Z1805,Z1805⟩,⟨Z2753,(R Z6898 u111 111),Z2753,Z2753⟩,⟨Z3778,Z7576,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R Z7643 u30 30),(R u65 Z21 65)⟩,⟨Z879,(R (R Z5016 u15 15) u106 106),Z879,Z879⟩,⟨(R u68 Z1854 68),(R Z6148 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),(R Z6965 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4270,(R Z7749 u30 30),(R u65 Z202 65)⟩,⟨(R u86 Z1120 86),Z5521,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2053,Z6422,Z2053,Z2053⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7126,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4510,(R (R (R Z7839 u46 46) u64 64) u104 104),(R u65 Z431 65)⟩,⟨Z1335,Z5678,Z1335,Z1335⟩,⟨(R u78 Z2384 78),(R Z6644 u111 111),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3323,(R Z7290 u111 111),Z3323,Z3323⟩⟩,⟨⟨Z639,Z4678,Z639,Z639⟩,⟨(R u32 Z1612 32),Z5806,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2678,Z6791,Z2678,Z2678⟩,⟨Z3619,(R Z7467 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,Z7665,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z945 91),(R Z5046 u15 15),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1911 117),(R Z6222 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2865,Z7009,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z263 78),Z4376,(R (R Z7768 u30 30) u64 64),(R u78 Z263 78)⟩,⟨(R u23 Z1146 23),Z5541,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R Z2158 u46 46),(R Z6492 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3097 124),(R Z7155 u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4548,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5707,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u48 Z2472 48),(R Z6676 u46 46),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3380,(R (R Z7384 u46 46) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z690 78),Z4708,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),Z5837,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2715,Z6832,Z2715,Z2715⟩,⟨Z3686,Z7501,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4067 u15 15),(R (R Z7684 u46 46) u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),Z5355,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u104 104),Z6308,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2910 u104 104),(R Z7034 u111 111),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z332 u87 87),Z4413,(R (R Z7791 u46 46) u111 111),(R Z332 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5562,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6548 u30 30) u104 104),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3158,Z7197,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),(R Z4573 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1468 u30 30),Z5742,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2580,(R Z6710 u64 64),Z2580,Z2580⟩,⟨Z3445,Z7423,Z3445,Z3445⟩⟩,⟨⟨Z733,(R Z4948 u15 15),Z733,Z733⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R (R Z6870 u46 46) u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,Z7539,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4098 u15 15),(R Z7712 u104 104),(R u68 Z167 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5384,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2016,Z6344,Z2016,Z2016⟩,⟨(R u121 Z2934 121),Z7082,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4477,(R (R Z7816 u64 64) u111 111),(R u68 Z372 68)⟩,⟨Z1291,Z5657,Z1291,Z1291⟩,⟨(R Z2316 u46 46),(R Z6598 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7242 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z619,Z4606,Z619,Z619⟩,⟨(R u78 Z1536 78),(R Z5767 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2634,(R Z6747 u64 64),Z2634,Z2634⟩,⟨Z3566,(R Z7444 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4994 u15 15),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1815,(R Z6062 u30 30),Z1815,Z1815⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3789,(R (R Z7596 u30 30) u64 64),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R Z7621 u104 104),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5002 u15 15) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z6080 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2782 117),Z6934,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4106 u15 15),(R (R Z7727 u46 46) u111 111),(R u68 Z172 68)⟩,⟨(R u86 Z1105 86),Z5393,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6362 u30 30),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2943 121),(R Z7094 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4490,(R Z7824 u111 111),(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),(R Z5663 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2326,(R Z6618 u111 111),Z2326,Z2326⟩,⟨(R Z3259 u123 123),(R (R Z7254 u30 30) u111 111),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u78 Z626 78),Z4618,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1553,(R Z5781 u106 106),Z1553,Z1553⟩,⟨Z2649,(R Z6758 u104 104),Z2649,Z2649⟩,⟨Z3589,(R Z7451 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7648 u30 30) u46 46),(R u65 Z26 65)⟩,⟨(R u86 Z895 86),(R Z5025 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R Z6978 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4291,(R (R (R Z7755 u30 30) u46 46) u104 104),(R u65 Z214 65)⟩,⟨(R u86 Z1125 86),Z5527,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2100 57),(R Z6440 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),(R Z7135 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4520,(R (R Z7845 u46 46) u64 64),(R Z461 u14 14)⟩,⟨Z1340,Z5685,Z1340,Z1340⟩,⟨(R u48 Z2404 48),(R (R Z6658 u46 46) u104 104),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,(R Z7306 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z679 78),Z4690,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5813,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u124 Z2694 124),Z6799,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3647,(R Z7477 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R Z7673 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R Z5053 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1925,(R Z6254 u30 30),Z1925,Z1925⟩,⟨(R Z2884 u64 64),(R Z7018 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z281,Z4386,Z7774,Z281⟩,⟨(R u23 Z1152 23),(R Z5547 u106 106),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2194,(R Z6512 u104 104),Z2194,Z2194⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7168 u46 46),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4554 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u32 Z1405 32),Z5717,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6688 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R (R Z7396 u64 64) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z695 78),Z4720,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1726,Z5862,Z1726,Z1726⟩,⟨(R u53 Z2725 53),(R Z6840 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3707,(R Z7511 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4079 u15 15),(R (R Z7694 u30 30) u111 111),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),Z5362,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u104 104),Z6320,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2918 57),Z7048,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4418,(R Z7800 u111 111),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z5575,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,(R (R Z6558 u30 30) u111 111),Z2242,Z2242⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7212 u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4582 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5749,Z1474,Z1474⟩,⟨Z2601,(R Z6725 u104 104),Z2601,Z2601⟩,⟨Z3491,(R Z7430 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z742,(R (R Z4969 u15 15) u106 106),Z742,Z742⟩,⟨Z1788,(R Z6008 u104 104),Z1788,Z1788⟩,⟨(R u117 Z2745 117),Z6876,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,(R Z7558 u111 111),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R (R Z7631 u64 64) u111 111),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z5007 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z6100 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6942 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4115 u15 15),(R (R Z7731 u64 64) u111 111),(R u1 Z176 1)⟩,⟨(R u86 Z1113 86),Z5406,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u48 Z2032 48),(R Z6378 u104 104),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2951 57),(R Z7112 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4498,(R (R Z7831 u64 64) u111 111),(R u65 Z418 65)⟩,⟨Z1322,(R Z5668 u106 106),Z1322,Z1322⟩,⟨(R Z2342 u111 111),(R Z6628 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3291 124),(R Z7269 u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4636,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u23 Z1568 23),(R Z5788 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R Z2663 u123 123),Z6779,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3595,Z7456,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R Z7654 u104 104),(R u65 Z30 65)⟩,⟨(R u86 Z903 86),(R Z5031 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1888 53),Z6176,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2834 117),(R Z6991 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z228,Z4300,(R (R Z7760 u30 30) u111 111),Z228⟩,⟨(R u23 Z1130 23),(R Z5532 u106 106),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R u121 Z2125 121),(R Z6456 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3090 124),(R Z7142 u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z469,Z4532,(R (R (R Z7850 u46 46) u64 64) u111 111),Z469⟩,⟨(R u91 Z1372 91),Z5696,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2412,(R (R Z6664 u104 104) u111 111),Z2412,Z2412⟩,⟨Z3357,(R Z7339 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z683 78),Z4695,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,Z5826,Z1659,Z1659⟩,⟨(R u124 Z2700 124),(R Z6805 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3674,(R (R Z7483 u46 46) u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3959,(R (R Z7677 u64 64) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z5332,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),(R Z6280 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2894,(R Z7025 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z309,Z4398,(R Z7781 u64 64),Z309⟩,⟨Z1182,Z5553,Z1182,Z1182⟩,⟨Z2210,Z6526,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z541,(R Z4559 u106 106),Z541,Z541⟩,⟨(R u91 Z1423 91),Z5724,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6696 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,Z7403,Z3418,Z3418⟩⟩,⟨⟨(R u78 Z699 78),(R Z4938 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1744,Z5871,Z1744,Z1744⟩,⟨(R u53 Z2731 53),Z6848,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3719,(R (R Z7527 u30 30) u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4086 u15 15),(R Z7701 u46 46),(R u68 Z160 68)⟩,⟨Z1018,Z5372,Z1018,Z1018⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨(R u57 Z2926 57),Z7074,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4470,(R (R Z7805 u104 104) u111 111),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5580,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2255 48),(R (R Z6568 u30 30) u64 64),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3205,Z7227,Z3205,Z3205⟩⟩,⟨⟨(R u68 Z587 68),(R Z4587 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1497,(R Z5757 u106 106),Z1497,Z1497⟩,⟨Z2608,Z6733,Z2608,Z2608⟩,⟨Z3501,(R Z7434 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z753 u111 111),(R Z4974 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1799,(R Z6018 u111 111),Z1799,Z1799⟩,⟨(R u117 Z2750 117),(R Z6883 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3763,Z7567,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R Z7640 u111 111),(R u1 Z17 1)⟩,⟨Z859,(R (R Z5012 u15 15) u106 106),Z859,Z859⟩,⟨(R u4 Z1838 4),Z6138,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2806,(R Z6958 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),Z4265,(R (R Z7744 u30 30) u46 46),(R u1 Z186 1)⟩,⟨(R u86 Z1117 86),Z5413,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u48 Z2044 48),(R Z6398 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2955 57),Z7119,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R (R Z7836 u64 64) u104 104),(R u65 Z427 65)⟩,⟨Z1329,Z5674,Z1329,Z1329⟩,⟨(R Z2347 u111 111),(R Z6638 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7282 u64 64) u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z635 78),Z4648,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1598 91),Z5795,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2669,Z6785,Z2669,Z2669⟩,⟨Z3615,(R Z7462 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7660,(R u65 Z34 65)⟩,⟨(R u23 Z924 23),(R Z5042 u15 15),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u117 Z1905 117),(R Z6212 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2846 117),Z7002,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4373,(R (R (R Z7765 u30 30) u46 46) u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u23 Z1135 23),Z5537,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2145,(R Z6478 u46 46),Z2145,Z2145⟩,⟨(R u124 Z3094 124),Z7147,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z493,Z4538,Z493,Z493⟩,⟨(R u91 Z1381 91),Z5701,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2459 48),(R (R Z6670 u64 64) u104 104),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3375,(R (R Z7361 u30 30) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z687 78),Z4705,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z5831,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2707 124),(R Z6826 u111 111),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3682,(R Z7488 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4059 u15 15),(R Z7681 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z5352,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1955,Z6298,Z1955,Z1955⟩,⟨Z2907,(R (R Z7031 u46 46) u111 111),Z2907,Z2907⟩⟩,⟨⟨(R Z328 u87 87),Z4406,(R (R Z7786 u64 64) u104 104),(R Z328 u87 87)⟩,⟨(R u32 Z1202 32),Z5558,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2217,(R Z6542 u30 30),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7190,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4569 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),Z5730,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2573,(R Z6704 u111 111),Z2573,Z2573⟩,⟨Z3427,Z7416,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z703 78),(R Z4944 u15 15),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1762 u106 106),Z5972,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),(R Z6859 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,Z7534,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4090 u15 15),(R Z7706 u104 104),(R u68 Z164 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z5380 u106 106),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1998,(R Z6338 u111 111),Z1998,Z1998⟩,⟨(R u121 Z2931 121),(R Z7079 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4474 u106 106),Z7810,(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z5653 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6582,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3211,(R Z7234 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z595,Z4600,Z595,Z595⟩,⟨(R u78 Z1532 78),(R Z5763 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2618,(R Z6744 u46 46),Z2618,Z2618⟩,⟨Z3539,(R Z7441 u111 111),Z3539,Z3539⟩⟩,⟨⟨(R Z757 u111 111),(R Z4991 u15 15),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1808,(R Z6028 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2754 53),Z6899,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3780,(R Z7577 u64 64),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7644 u30 30),(R u65 Z22 65)⟩,⟨(R Z885 u22 22),(R (R Z5017 u15 15) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1859 68),(R Z6154 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6968 u111 111),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4274 u106 106),(R (R Z7750 u30 30) u46 46),(R u65 Z206 65)⟩,⟨(R u86 Z1121 86),(R Z5522 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2083,(R Z6425 u104 104),Z2083,Z2083⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7129 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z436,Z4511,(R (R Z7840 u104 104) u111 111),Z436⟩,⟨Z1336,Z5679,Z1336,Z1336⟩,⟨(R u78 Z2394 78),Z6646,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3331,(R (R Z7291 u64 64) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z640,Z4679,Z640,Z640⟩,⟨(R u32 Z1614 32),Z5807,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2690 u60 60),(R Z6792 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3620,(R Z7468 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R Z7666 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z952 91),(R Z5047 u15 15),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1913 117),(R Z6224 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2878,(R Z7010 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z264 86),Z4378,(R Z7770 u104 104),(R u86 Z264 86)⟩,⟨(R u23 Z1147 23),(R Z5542 u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨(R Z2159 u46 46),(R Z6494 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3098 124),(R (R Z7159 u46 46) u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4549,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5709 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6678 u111 111),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3382,(R (R Z7385 u104 104) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z691 78),Z4714,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1706,Z5855,Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z6833 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,(R Z7502 u30 30),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4073 u15 15),(R (R Z7686 u64 64) u111 111),(R u4 Z150 4)⟩,⟨(R u68 Z1004 68),Z5357,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u104 104),(R Z6310 u30 30),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2911 u104 104),(R (R Z7035 u64 64) u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z334,Z4414,(R (R Z7793 u46 46) u64 64),Z334⟩,⟨Z1235,Z5564,Z1235,Z1235⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6550 u30 30),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7198 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4574 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),Z5743,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,Z6716,Z2581,Z2581⟩,⟨Z3446,(R Z7424 u30 30),Z3446,Z3446⟩⟩,⟨⟨Z734,(R Z4950 u15 15),Z734,Z734⟩,⟨Z1771,Z5998,Z1771,Z1771⟩,⟨(R u117 Z2741 117),(R (R Z6871 u104 104) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,Z7544,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4101 u15 15),(R (R Z7719 u46 46) u104 104),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z5388,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,(R Z6346 u64 64),Z2022,Z2022⟩,⟨(R u121 Z2939 121),Z7087,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4479,(R Z7817 u64 64),(R u68 Z377 68)⟩,⟨Z1296,Z5658,Z1296,Z1296⟩,⟨(R Z2318 u46 46),Z6602,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7245 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4607,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5775 u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2635,Z6749,Z2635,Z2635⟩,⟨Z3569,(R (R Z7447 u30 30) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z785 78),(R Z4997 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1816,(R Z6064 u30 30),Z1816,Z1816⟩,⟨(R u53 Z2759 53),(R Z6914 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3793,(R Z7611 u64 64),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R (R Z7622 u64 64) u104 104),(R u1 Z8 1)⟩,⟨Z833,(R Z5003 u15 15),Z833,Z833⟩,⟨(R u4 Z1827 4),(R Z6086 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6938,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4108 u15 15),(R Z7728 u46 46),(R u68 Z173 68)⟩,⟨(R u86 Z1107 86),Z5395,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6370,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2944 121),Z7107,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4493,(R (R Z7827 u46 46) u111 111),(R u1 Z398 1)⟩,⟨(R Z1313 u30 30),(R Z5664 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2328,(R Z6620 u111 111),Z2328,Z2328⟩,⟨(R (R Z3260 u111 111) u123 123),(R (R Z7256 u30 30) u64 64),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u78 Z627 78),Z4620,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5782 u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2658,(R Z6761 u111 111),Z2658,Z2658⟩,⟨Z3591,(R (R Z7452 u30 30) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R (R Z7649 u30 30) u111 111),(R u65 Z27 65)⟩,⟨(R u86 Z897 86),(R Z5027 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1874 53),Z6163,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6979 u111 111),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4292,(R (R (R Z7756 u30 30) u104 104) u111 111),(R u65 Z218 65)⟩,⟨(R u86 Z1126 86),Z5528,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),(R (R Z7136 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4521,(R Z7846 u111 111),(R Z462 u14 14)⟩,⟨(R u91 Z1368 91),Z5686,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u48 Z2406 48),(R (R Z6660 u46 46) u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R Z7319 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z680 78),Z4691,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5816,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u124 Z2697 124),(R Z6800 u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3651,(R (R Z7478 u64 64) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3930,(R (R Z7674 u46 46) u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R Z5056 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z6262,Z1931,Z1931⟩,⟨(R Z2885 u64 64),(R Z7021 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u23 Z291 23),Z4388,(R Z7775 u64 64),(R u23 Z291 23)⟩,⟨(R u23 Z1153 23),(R Z5549 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2196,(R Z6518 u46 46),Z2196,Z2196⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R Z7169 u46 46) u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z532,(R Z4556 u106 106),Z532,Z532⟩,⟨(R u32 Z1406 32),Z5719,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6690 u46 46) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7397 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),Z4730,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,⟨(R u53 Z2726 53),(R (R Z6842 u30 30) u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3710,Z7514,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4080 u15 15),(R (R Z7696 u30 30) u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z5365,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,Z6324,Z1977,Z1977⟩,⟨(R u57 Z2920 57),(R Z7052 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4419,Z7801,(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5576,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u48 Z2243 48),(R (R Z6560 u30 30) u111 111),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7220,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4584 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,Z5752,Z1476,Z1476⟩,⟨Z2602,(R Z6728 u111 111),Z2602,Z2602⟩,⟨Z3493,(R Z7431 u111 111),Z3493,Z3493⟩⟩,⟨⟨Z743,(R Z4970 u15 15),Z743,Z743⟩,⟨Z1792,Z6010,Z1792,Z1792⟩,⟨(R u117 Z2747 117),(R Z6879 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,Z7559,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7633 u30 30),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5008 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2787 117),(R Z6945 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4118 u15 15),(R (R Z7735 u30 30) u104 104),(R u1 Z180 1)⟩,⟨(R u86 Z1114 86),Z5407,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2033,(R Z6379 u104 104),Z2033,Z2033⟩,⟨(R u57 Z2952 57),(R Z7114 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4499,(R (R Z7833 u46 46) u104 104),(R u65 Z421 65)⟩,⟨Z1325,(R Z5670 u106 106),Z1325,Z1325⟩,⟨(R Z2344 u111 111),(R Z6630 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3292,(R Z7275 u111 111),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z632 78),Z4642,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1591 91),Z5790,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2665 u123 123),Z6780,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3596,(R Z7457 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7656 u46 46),(R u65 Z31 65)⟩,⟨(R u86 Z908 86),(R Z5032 u15 15),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1891 53),(R Z6194 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2835 117),(R Z6992 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4306,(R (R Z7762 u30 30) u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u23 Z1131 23),Z5533,(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3091 124),Z7143,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4533,(R (R Z7851 u46 46) u64 64),(R u78 Z472 78)⟩,⟨(R u91 Z1373 91),Z5697,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2413,(R Z6666 u104 104),Z2413,Z2413⟩,⟨Z3359,(R Z7342 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z684 78),Z4696,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),Z5827,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2701 124),(R Z6819 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3675,(R Z7484 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3967,(R Z7678 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z5335,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),(R Z6284 u111 111),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2900,(R (R Z7026 u64 64) u104 104),Z2900,Z2900⟩⟩,⟨⟨Z311,Z4400,(R Z7782 u104 104),Z311⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5554,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2212,(R Z6530 u64 64),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7176,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z546,(R Z4560 u106 106),Z546,Z546⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5726,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6698 u46 46) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R Z7405 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z700 78),(R Z4940 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1750,Z5958,Z1750,Z1750⟩,⟨(R u53 Z2732 53),Z6851,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,(R (R Z7530 u30 30) u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4087 u15 15),(R Z7702 u111 111),(R u68 Z161 68)⟩,⟨Z1023,(R Z5374 u106 106),Z1023,Z1023⟩,⟨Z1986,Z6332,Z1986,Z1986⟩,⟨(R u57 Z2927 57),(R Z7076 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4471,(R Z7806 u104 104),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5582,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2266 u60 60),Z6570,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3206,(R Z7228 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z589 68),(R Z4588 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R Z5759 u106 106),Z1498,Z1498⟩,⟨Z2610,Z6734,Z2610,Z2610⟩,⟨Z3505,Z7436,Z3505,Z3505⟩⟩,⟨⟨(R Z754 u111 111),(R Z4975 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1802,(R Z6020 u111 111),Z1802,Z1802⟩,⟨(R u117 Z2751 117),Z6887,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,(R Z7568 u30 30),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7641,(R u1 Z18 1)⟩,⟨Z864,(R (R Z5013 u15 15) u106 106),Z864,Z864⟩,⟨(R u68 Z1848 68),Z6139,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2807 53),(R Z6961 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4267,(R (R Z7747 u30 30) u64 64),(R u1 Z192 1)⟩,⟨(R u86 Z1118 86),Z5414,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u48 Z2047 48),(R Z6410 u30 30),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2956 57),(R Z7122 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4508,(R (R (R Z7837 u46 46) u104 104) u111 111),(R u65 Z428 65)⟩,⟨Z1331,Z5675,Z1331,Z1331⟩,⟨Z2382,(R Z6640 u46 46),Z2382,Z2382⟩,⟨Z3317,(R (R Z7287 u46 46) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z637,Z4673,Z637,Z637⟩,⟨(R (R Z1603 u87 87) u96 96),Z5802,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2670,(R Z6787 u104 104),Z2670,Z2670⟩,⟨Z3616,(R Z7464 u46 46),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7661 u104 104),Z35⟩,⟨(R u23 Z930 23),(R Z5043 u15 15),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u117 Z1907 117),Z6214,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2857 u87 87),(R Z7003 u104 104),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u86 Z257 86),Z4374,(R (R Z7766 u30 30) u111 111),(R u86 Z257 86)⟩,⟨(R u23 Z1137 23),Z5538,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2151,(R Z6489 u64 64),Z2151,Z2151⟩,⟨(R u124 Z3095 124),Z7150,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4540,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1384 91),Z5703,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2461 48),(R (R Z6672 u64 64) u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3376,(R Z7369 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z688 78),Z4706,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1698 65),Z5833,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2709 124),(R Z6828 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3683,Z7493,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4065 u15 15),(R (R Z7682 u46 46) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R Z5353 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1967,Z6302,Z1967,Z1967⟩,⟨(R Z2908 u104 104),(R Z7032 u46 46),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z329,Z4407,(R Z7787 u46 46),Z329⟩,⟨(R u86 Z1221 86),Z5560,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2219,(R (R Z6545 u30 30) u104 104),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7191,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4570 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),Z5731,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2576,(R (R Z6706 u64 64) u111 111),Z2576,Z2576⟩,⟨Z3441,(R Z7417 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z704 78),(R Z4946 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1763 u106 106),Z5975,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),(R Z6860 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3733,(R Z7535 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4091 u15 15),(R Z7708 u46 46),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5381 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2000,(R Z6340 u111 111),Z2000,Z2000⟩,⟨(R u121 Z2932 121),Z7080,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4475 u106 106),(R (R Z7812 u46 46) u111 111),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5654,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6590 u111 111),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z7235 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,Z4601,Z599,Z599⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5764 u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2622,(R Z6745 u111 111),Z2622,Z2622⟩,⟨Z3540,Z7442,Z3540,Z3540⟩⟩,⟨⟨Z758,(R (R Z4992 u15 15) u106 106),Z758,Z758⟩,⟨Z1813,Z6042,Z1813,Z1813⟩,⟨(R u53 Z2755 53),(R Z6900 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3782,Z7586,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R Z7645 u30 30),(R u65 Z23 65)⟩,⟨(R Z887 u22 22),(R (R Z5019 u15 15) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1860 68),(R Z6156 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4275 u106 106),(R (R Z7751 u30 30) u111 111),(R u65 Z208 65)⟩,⟨(R u86 Z1122 86),Z5523,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2086 57),(R Z6428 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),(R Z7132 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,Z4512,(R (R (R Z7841 u64 64) u104 104) u111 111),Z440⟩,⟨Z1337,Z5681,Z1337,Z1337⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6652 u64 64),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3337,(R Z7292 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z641,Z4680,Z641,Z641⟩,⟨(R u32 Z1623 32),Z5809,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2691 u60 60),Z6793,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3637,Z7472,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R Z7667 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z958 91),(R Z5049 u15 15),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1914 117),(R Z6232 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2880 u64 64),(R Z7013 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4380,Z7771,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u23 Z1149 23),(R Z5543 u106 106),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2161 u46 46),Z6502,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7160 u104 104) u111 111),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z523,Z4550,Z523,Z523⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5713 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6680 u111 111),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3384,(R (R Z7387 u64 64) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z692 78),Z4716,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R Z6836 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,Z7504,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4074 u15 15),(R (R Z7691 u30 30) u104 104),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z5358,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1973 u104 104),(R Z6312 u30 30),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2914 57),(R Z7036 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4415,(R (R Z7795 u64 64) u111 111),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5565,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u123 123),(R Z6552 u30 30),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7199 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4575 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),Z5745,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,Z6717,Z2582,Z2582⟩,⟨Z3477,Z7427,Z3477,Z3477⟩⟩,⟨⟨Z736,(R Z4951 u15 15),Z736,Z736⟩,⟨Z1777,Z5999,Z1777,Z1777⟩,⟨(R u117 Z2742 117),(R Z6872 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3739,(R Z7545 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4102 u15 15),(R (R Z7720 u104 104) u111 111),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z5389,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6348 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2940 121),Z7088,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4480,(R (R Z7819 u46 46) u104 104),(R Z384 u104 104)⟩,⟨Z1302,Z5659,Z1302,Z1302⟩,⟨(R Z2319 u46 46),(R Z6606 u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3237,(R Z7250 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4608,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 Z1544 86),(R Z5777 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2639,Z6750,Z2639,Z2639⟩,⟨Z3581,(R Z7448 u30 30),Z3581,Z3581⟩⟩,⟨⟨(R u78 Z786 78),(R Z4998 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨(R u53 Z2761 53),(R Z6916 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3794,(R Z7615 u111 111),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,Z7625,(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z5004 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z6088 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),Z6939,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4113 u15 15),(R (R Z7729 u46 46) u64 64),(R u68 Z174 68)⟩,⟨(R u86 Z1108 86),Z5396,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2029 u111 111),Z6374,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7108 u30 30),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u1 Z404 1),Z4494,(R (R Z7829 u46 46) u64 64),(R u1 Z404 1)⟩,⟨Z1316,(R Z5666 u106 106),Z1316,Z1316⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,⟨(R Z3261 u111 111),(R Z7262 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z628 78),Z4629,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1557 32),(R Z5784 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2660 u123 123),(R Z6763 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3593,Z7453,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7650 u30 30),(R u65 Z28 65)⟩,⟨Z899,(R Z5028 u15 15),Z899,Z899⟩,⟨(R u53 Z1879 53),(R Z6166 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6981 u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4293,(R (R (R Z7758 u30 30) u64 64) u104 104),(R u65 Z219 65)⟩,⟨(R u86 Z1127 86),Z5530,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2121 121),(R Z6446 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3013 57),Z7137,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z464,Z4523,(R (R Z7847 u64 64) u111 111),Z464⟩,⟨(R u91 Z1369 91),Z5693,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2407 48),(R (R Z6661 u104 104) u111 111),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3353,(R Z7333 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z681 78),Z4692,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5823,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2698,(R Z6803 u111 111),Z2698,Z2698⟩,⟨Z3671,(R Z7479 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,Z3942,(R (R Z7675 u104 104) u111 111),Z88⟩,⟨(R u4 Z978 4),Z5328,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z6272 u104 104),Z1937,Z1937⟩,⟨Z2890,(R (R Z7023 u46 46) u104 104),Z2890,Z2890⟩⟩,⟨⟨(R u23 Z297 23),Z4390,(R Z7776 u104 104),(R u23 Z297 23)⟩,⟨(R u23 Z1154 23),(R Z5550 u106 106),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2198,(R Z6520 u46 46),Z2198,Z2198⟩,⟨Z3105,(R Z7170 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z535 91),(R Z4557 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5721,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6692 u46 46) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,Z7399,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z697 78),Z4731,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1736,Z5865,Z1736,Z1736⟩,⟨(R u53 Z2728 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3712,(R Z7518 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4082 u15 15) u106 106),Z7697,(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z5369,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1981,(R Z6326 u104 104),Z1981,Z1981⟩,⟨(R u57 Z2921 57),Z7070,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R Z7803 u104 104),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,(R Z6562 u30 30),Z2246,Z2246⟩,⟨Z3198,(R Z7221 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z581 68),(R Z4585 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,(R Z5753 u106 106),Z1495,Z1495⟩,⟨Z2606,(R Z6730 u64 64),Z2606,Z2606⟩,⟨Z3495,Z7432,Z3495,Z3495⟩⟩,⟨⟨Z745,(R Z4971 u15 15),Z745,Z745⟩,⟨Z1796,(R Z6014 u46 46),Z1796,Z1796⟩,⟨(R u117 Z2748 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3761,(R Z7562 u46 46),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R Z7637 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5010 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z6112,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6951,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4120 u15 15),(R Z7736 u30 30),(R u1 Z181 1)⟩,⟨(R u86 Z1115 86),Z5410,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2034,(R Z6386 u46 46),Z2034,Z2034⟩,⟨(R u57 Z2953 57),(R Z7115 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4500,(R (R Z7834 u104 104) u111 111),(R u65 Z422 65)⟩,⟨Z1326,(R Z5671 u106 106),Z1326,Z1326⟩,⟨(R Z2345 u111 111),(R Z6632 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u124 Z3295 124),(R (R Z7279 u46 46) u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4644,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1592 91),Z5792,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2666,Z6781,Z2666,Z2666⟩,⟨Z3613,(R Z7458 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7657 u111 111),(R u65 Z32 65)⟩,⟨Z914,(R Z5034 u15 15),Z914,Z914⟩,⟨(R u117 Z1900 117),Z6202,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),(R (R Z6998 u30 30) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4310,(R (R (R Z7763 u30 30) u46 46) u111 111),(R Z250 u14 14)⟩,⟨(R u23 Z1132 23),Z5534,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u121 Z2128 121),(R Z6469 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3092 124),(R Z7144 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4535,(R (R Z7852 u64 64) u111 111),(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),Z5698,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2415,(R Z6668 u104 104),Z2415,Z2415⟩,⟨Z3372,(R Z7347 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z685 78),Z4701,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),Z5828,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2703 124),(R Z6823 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3677,(R (R Z7485 u46 46) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4057 u15 15),(R Z7679 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z5338,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),(R Z6290 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2903,(R Z7028 u111 111),Z2903,Z2903⟩⟩,⟨⟨Z316,Z4402,(R (R Z7783 u46 46) u104 104),Z316⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5555,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2213,(R Z6538 u30 30),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7182 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4565 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5727,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6700 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,(R Z7410 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4942 u15 15) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1760 u106 106),Z5962,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),(R Z6855 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,Z7531,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4088 u15 15),Z7703,(R u68 Z162 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z5376 u106 106),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1990,(R Z6334 u46 46),Z1990,Z1990⟩,⟨(R u57 Z2928 57),Z7077,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4472,(R (R Z7807 u64 64) u104 104),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5583,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u124 Z2276 124),(R Z6577 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3208,Z7229,Z3208,Z3208⟩⟩,⟨⟨(R u68 Z590 68),Z4590,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,(R Z5760 u106 106),Z1499,Z1499⟩,⟨Z2611,Z6740,Z2611,Z2611⟩,⟨Z3536,(R Z7438 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z755 u111 111),(R Z4977 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1803,Z6022,Z1803,Z1803⟩,⟨(R u117 Z2752 117),Z6893,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3776,Z7573,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R Z7642 u64 64),(R u65 Z20 65)⟩,⟨Z873,(R (R Z5015 u15 15) u106 106),Z873,Z873⟩,⟨(R u68 Z1853 68),(R Z6145 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),Z6964,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z193 1),Z4268,(R (R Z7748 u30 30) u104 104),(R u1 Z193 1)⟩,⟨(R u86 Z1119 86),Z5417,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u48 Z2050 48),Z6418,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7124 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4509,(R (R Z7838 u46 46) u104 104),(R u65 Z430 65)⟩,⟨Z1334,Z5676,Z1334,Z1334⟩,⟨(R u78 Z2383 78),(R Z6642 u111 111),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3321,(R (R Z7289 u46 46) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z638,Z4674,Z638,Z638⟩,⟨(R u32 Z1611 32),Z5805,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2672,(R Z6789 u46 46),Z2672,Z2672⟩,⟨Z3617,Z7466,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R Z7663 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z941 u27 27),(R Z5045 u15 15),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1909 117),(R Z6218 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,(R Z7006 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4375,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u23 Z1143 23),Z5540,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z2157 u46 46),(R Z6490 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3096 124),(R Z7151 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4546,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5704,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u48 Z2463 48),(R Z6674 u46 46),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3378,(R Z7376 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z689 78),Z4707,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z5834,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2710 124),Z6831,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3684,Z7499,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4066 u15 15),(R Z7683 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z5354,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,Z6306,Z1968,Z1968⟩,⟨(R Z2909 u104 104),(R (R Z7033 u46 46) u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z330 u87 87),Z4408,(R Z7788 u111 111),(R Z330 u87 87)⟩,⟨(R u86 Z1224 86),Z5561,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2224,(R (R Z6546 u30 30) u104 104),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7196 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4572 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2579,(R (R Z6708 u64 64) u111 111),Z2579,Z2579⟩,⟨Z3443,(R Z7422 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z732,(R Z4947 u15 15),Z732,Z732⟩,⟨(R Z1764 u106 106),(R Z5992 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2739 117),(R Z6862 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3735,(R Z7538 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4092 u15 15),(R Z7711 u64 64),(R u68 Z166 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5382,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2001,Z6342,Z2001,Z2001⟩,⟨(R u121 Z2933 121),(R Z7081 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4476 u106 106),(R (R Z7814 u46 46) u64 64),(R u68 Z371 68)⟩,⟨Z1288,Z5655,Z1288,Z1288⟩,⟨Z2310,(R Z6592 u111 111),Z2310,Z2310⟩,⟨(R Z3233 u64 64),(R Z7237 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u86 Z1535 86),(R Z5766 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2623,Z6746,Z2623,Z2623⟩,⟨Z3563,(R Z7443 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4993 u15 15),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1814,Z6044,Z1814,Z1814⟩,⟨(R u53 Z2756 53),Z6904,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3787,(R Z7588 u30 30),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R (R Z7646 u30 30) u104 104),(R u65 Z24 65)⟩,⟨Z888,(R (R Z5020 u15 15) u106 106),Z888,Z888⟩,⟨(R u68 Z1864 68),(R Z6158 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z6972 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4276 u106 106),(R (R Z7753 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1123 86),Z5524,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u57 Z2089 57),(R Z6434 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z450,(R Z4514 u106 106),(R (R Z7842 u64 64) u104 104),Z450⟩,⟨Z1338,Z5682,Z1338,Z1338⟩,⟨(R u48 Z2402 48),(R Z6654 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩,⟨⟨Z644,Z4686,Z644,Z644⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5810,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R Z2692 u60 60),Z6797,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3642,(R (R Z7475 u46 46) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R Z7670 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),(R Z5050 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1917 117),Z6234,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),Z7014,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4382 u106 106),(R Z7772 u46 46),(R u78 Z269 78)⟩,⟨(R u23 Z1150 23),(R Z5545 u106 106),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2162 u46 46),(R Z6509 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R (R Z7162 u64 64) u104 104),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u91 Z525 91),Z4551,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5715 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6682,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3385,(R Z7393 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z693 78),Z4718,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1718,Z5858,Z1718,Z1718⟩,⟨(R u53 Z2723 53),Z6837,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3691,(R Z7506 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4077 u15 15),(R Z7692 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z5359,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u104 104),Z6318,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2916 57),Z7038,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4416,(R Z7796 u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),Z5572,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z6554 u30 30) u46 46),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7200,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4576 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),Z5746,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2585,Z6723,Z2585,Z2585⟩,⟨Z3483,(R Z7428 u104 104),Z3483,Z3483⟩⟩,⟨⟨Z737,(R Z4967 u15 15),Z737,Z737⟩,⟨Z1782,Z6002,Z1782,Z1782⟩,⟨(R u117 Z2743 117),(R (R Z6873 u64 64) u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3741,(R (R Z7553 u46 46) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4103 u15 15),(R (R Z7722 u64 64) u104 104),(R u68 Z170 68)⟩,⟨(R u86 Z1103 86),Z5391,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6350,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2941 121),(R Z7091 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,Z4481,(R (R Z7820 u104 104) u111 111),Z387⟩,⟨Z1304,Z5661,Z1304,Z1304⟩,⟨(R Z2320 u46 46),Z6610,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3246,(R Z7252 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4614,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z5778 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2645,Z6752,Z2645,Z2645⟩,⟨Z3585,(R (R Z7449 u30 30) u46 46),Z3585,Z3585⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5000 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1818,(R Z6077 u104 104),Z1818,Z1818⟩,⟨(R u117 Z2780 117),(R Z6931 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3795,(R Z7617 u64 64),Z3795,Z3795⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34577 ok34577)
