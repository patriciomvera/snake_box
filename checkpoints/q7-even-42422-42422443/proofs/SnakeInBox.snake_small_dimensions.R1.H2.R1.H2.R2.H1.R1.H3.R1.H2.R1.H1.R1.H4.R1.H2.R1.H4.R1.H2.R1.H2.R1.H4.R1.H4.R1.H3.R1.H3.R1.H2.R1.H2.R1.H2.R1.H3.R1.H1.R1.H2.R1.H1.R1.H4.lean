import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28514 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 112159112134700) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 1080962874132348980) (lf 1400995) (lf 1400995)) (node (lf 936861435992506508) (lf 6789122472035066576908) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927759) (lf 127555966140476) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 1144014369970962486) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1008908577555562554) (lf 33538930286613) (lf 33538930286613)) (node (lf 745555) (lf 5903633724897170210836) (lf 745555) (lf 745555)) (lf 8523800679)) (node (node (lf 5838675991) (lf 1135024762902249558) (lf 5838675991) (lf 5838675991)) (node (lf 11585104749883086422042) (lf 9298239994716249522262) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 999913476552523798) (lf 140202833862863) (lf 140202833862863)) (lf 3195157)) (node (node (lf 270353) (lf 1026920777309929516) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 16845586458) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 7231952429390097743908) (lf 62129454243881) (lf 62129454243881)) (lf 3277145))) (node (node (node (lf 1597603) (lf 138547525812268) (lf 1597603) (lf 1597603)) (node (lf 11879669903) (lf 7600896327959819272246) (lf 11879669903) (lf 11879669903)) (node (lf 122609573945487) (lf 999902480764993548) (lf 122609573945487) (lf 122609573945487)) (node (lf 111225344864161882050265136) (lf 14899789894) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731956875) (lf 1135009369000722439) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 8265069198701746569292) (lf 101716973625493) (lf 101716973625493)) (node (lf 565269) (lf 7305649324896429572116) (lf 565269) (lf 565269)) (lf 1024123)) (node (node (lf 5972893717) (lf 138547525812314) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 1144046255204073562) (lf 8389107771) (lf 8389107771)) (node (lf 123710025113761) (lf 122058542628890) (lf 123710025113761) (lf 123710025113761)) (lf 3260709)) (node (node (lf 88253503491431971867082756) (lf 1144026463994478636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 124807321878576) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 14899511332) (lf 893027) (lf 893027)) (lf 3359079))) (node (node (node (lf 1237127) (lf 1035926879268028468) (lf 1237127) (lf 1237127)) (node (lf 1071961176328683662) (lf 1080963973643976758) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412305) (lf 999881590177972238) (lf 53331750412305) (lf 53331750412305)) (lf 958547)) (node (node (lf 10805715087) (lf 1035940071326973957) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957927) (lf 9298167931624653324364) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 118757188632596) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884832141422)) (node (node (lf 6107127819) (lf 1135032458745249797) (lf 6107127819) (lf 6107127819)) (node (lf 139650796044470) (lf 9372026979807314968678) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 96767761055776) (lf 57731139018789) (lf 57731139018789)) (lf 3424567)) (node (node (lf 15503532199) (lf 1026943867054456876) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 1130531062436134972) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 999902483180912688) (lf 1958115) (lf 1958115)) (lf 3391859))) (node (node (node (lf 1646737) (lf 963870384875814966) (lf 1646737) (lf 1646737)) (node (lf 3959840803) (lf 918836584605384762) (lf 3959840803) (lf 3959840803)) (node (lf 132505178595473) (lf 90169483231246) (lf 132505178595473) (lf 132505178595473)) (lf 1859763)) (node (node (lf 12013707411) (lf 1026933973664432206) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 8855446074954330406990) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 999887088273063958) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 12684796045) (lf 1144046255204073477) (lf 12684796045) (lf 12684796045)) (node (lf 14161600707) (lf 16845488142) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 108862389141536) (lf 65427989127207) (lf 65427989127207)) (lf 3342661)) (node (node (lf 7046897705) (lf 837768492777685044) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 16846028880) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 936853188446388280) (lf 7315693645) (lf 7315693645)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 6040158213) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 8855446060660679245876) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 855774098549407756) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194319) (lf 13960200272) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 102260621656069) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 1135009369000984634) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 6051252713483388846100) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 118209782145171) (lf 125351037190149) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648939) (lf 1035951066443415642) (lf 103916399648939) (lf 103916399648939)) (node (lf 139653010940118) (lf 127553416003606) (lf 139653010940118) (lf 139653010940118)) (lf 3211543)) (node (node (lf 15100813457) (lf 102260621656108) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 15235022880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 855787294299750436) (lf 15638257893) (lf 15638257893)) (lf 3473755))) (node (node (node (lf 172037) (lf 837768495663366196) (lf 172037) (lf 172037)) (node (lf 12819243151) (lf 9297996782744185028662) (lf 12819243151) (lf 12819243151)) (node (lf 131406606491791) (lf 107761535320076) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057856721) (lf 14899871824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 963882479503720524) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 8265105227498765598796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 96766955749396) (lf 48934106488855) (lf 48934106488855)) (lf 2072827)) (node (node (lf 10268893333) (lf 1026943869269082208) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 9371972933313251541088) (lf 8389107765) (lf 8389107765)) (node (lf 123709958062240) (lf 114359544709146) (lf 123709958062240) (lf 123709958062240)) (lf 3309863)) (node (node (lf 99517145063587) (lf 1080977167783411756) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028807) (lf 1022420481854636088) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 8560118003799113007142) (lf 909411) (lf 909411)) (lf 3506535))) (node (node (node (lf 79791760605869320014184452) (lf 1135006070465789957) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 9298167919530025418806) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 7231817309306648477710) (lf 62127843418129) (lf 62127843418129)) (lf 974899)) (node (node (lf 11879456909) (lf 1135019264605519877) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 9298185946023162839116) (lf 101717107859607) (lf 101717107859607)) (node (lf 972895731106496662) (lf 855768601662275606) (lf 972895731106496662) (lf 972895731106496662)) (lf 1720444884832141422)) (node (node (lf 12550627475) (lf 1144039658604183652) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 1022431474018287628) (lf 3825606689) (lf 3825606689)) (node (lf 107598678058756990325784612) (lf 999900283083882528) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359035)) (node (node (lf 15503646887) (lf 1135032458745249836) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 16845865020) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 972881984928546864) (lf 1859787) (lf 1859787)) (lf 3252619))) (node (node (node (lf 7379454317793767374980) (lf 1008906381149601846) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 8855355991966666555450) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 101164599672846) (lf 123709085556881) (lf 123709085556881)) (lf 8389566565)) (node (node (lf 14161207443) (lf 1135020364117164037) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 9371972923417646891086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 794715) (lf 96767089967126) (lf 794715) (lf 794715)) (lf 3293449)) (node (node (lf 103364831690892) (lf 1144052852273938437) (lf 103364831690892) (lf 103364831690892)) (node (lf 6778560579) (lf 1022425976996937748) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563297027211302) (lf 999917875270189088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440975)) (node (node (lf 15637749927) (lf 9371783757939645825076) (lf 15637749927) (lf 15637749927)) (node (lf 5436448837) (lf 2056414) (lf 5436448837) (lf 5436448837)) (node (lf 7315497005) (lf 107764488110136) (lf 7315497005) (lf 7315497005)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 125353251864620) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 9298185932829023305780) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551566) (lf 6789194529629104635916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958119) (lf 15570813032) (lf 1958119) (lf 1958119))) (node (node (lf 9887797121270128132100) (lf 1026922978548154426) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447603) (lf 9298167921729048674362) (lf 103916265447603) (lf 103916265447603)) (node (lf 680005) (lf 7674566191972782178324) (lf 680005) (lf 680005)) (lf 16443449529)) (node (node (lf 963870386017198214) (lf 126452763508826) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015911276699) (lf 1035953265466703962) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 7674566195271317061658) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 11208532131) (lf 1144016568389681196) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1130506871569350692) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 882809991575666724) (lf 15638257833) (lf 15638257833)) (lf 3490145))) (node (node (node (lf 1220741) (lf 918833289090400308) (lf 1220741) (lf 1220741)) (node (lf 12819193999) (lf 8412634131997808754742) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 14899314700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1085498367919587536)) (node (node (lf 5435957263) (lf 112159246467148) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 1026932871938129996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 103364025614356) (lf 122610110882003) (lf 122610110882003)) (lf 8389566525)) (node (node (lf 10805780629) (lf 1135030260326170720) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 9372026976508780085344) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 6789140497428692369440) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 1026913085091496068) (lf 1026938369496236076) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 16845832248) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 12752044070) (lf 811051) (lf 811051)) (lf 3285391))) (node (node (node (lf 1384583) (lf 1144013270459334708) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 9298185933928534933558) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 6051252710184853962766) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056437)) (node (node (lf 14027202705) (lf 1144026463994478597) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9298239989218691383372) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 999883789738131478) (lf 6510288983) (lf 6510288983)) (lf 140204511576254)) (node (node (lf 10805797005) (lf 1135033558256893957) (lf 10805797005) (lf 10805797005)) (node (lf 175925887369248) (lf 1022399588314824718) (lf 175925887369248) (lf 175925887369248)) (node (lf 134705812644005) (lf 936853186835775520) (lf 134705812644005) (lf 134705812644005)) (lf 3506491)) (node (node (lf 3288670247) (lf 1144040757645852716) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 2056382) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 108863462883376) (lf 1663147) (lf 1663147)) (lf 3375485))) (node (node (node (lf 2885787659) (lf 1080963975053443126) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 8265069188806141919290) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966728) (lf 107761669537806) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 7852564533)) (node (node (lf 1220629) (lf 117656670388310) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1026938369496268886) (lf 12416622761) (lf 12416622761)) (node (lf 1024091) (lf 101165136543766) (lf 1024091) (lf 1024091)) (lf 3244301)) (node (node (lf 2214813711) (lf 918833285130780716) (lf 2214813711) (lf 2214813711)) (node (lf 125907571876035) (lf 1022401787874983958) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071984270166999206) (lf 6789149506826970382372) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3244369)) (node (node (lf 12416589993) (lf 8412634130898297126964) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 6051171644292049518604) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 972881985733853244) (lf 16980484325) (lf 16980484325)) (lf 138547391594503)))) (node (node (node (node (lf 1335435) (lf 131950455947308) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 9298239976024551850036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 999895883695128588) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 118760409858116) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 1080966174076698682) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 9298239979323086733370) (lf 103915996995733) (lf 103915996995733)) (node (lf 958553) (lf 6493992585651732906004) (lf 958553) (lf 958553)) (lf 16376332472)) (node (node (lf 3825410071) (lf 131950455947354) (lf 3825410071) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 1080990361923141722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 96767358402586) (lf 53332287299617) (lf 53332287299617)) (lf 3359011)) (node (node (lf 8338730055520019054755) (lf 1008918473160097836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1022420480646676518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145161) (lf 107763145932836) (lf 16175145161) (lf 16175145161)) (lf 3424613))) (node (node (node (lf 188423) (lf 1008905281503756340) (lf 188423) (lf 188423)) (node (lf 1071961176731369638) (lf 9298086854736732602422) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412365) (lf 855766402102116366) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367650955440)) (node (node (lf 3288604689) (lf 1026932871938015237) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695334) (lf 1144026463994593356) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881943) (lf 12751896596) (lf 122610110881943) (lf 122610110881943)) (lf 1139548161054703804)) (node (node (lf 14563942553) (lf 1035953267547095140) (lf 14563942553) (lf 14563942553)) (node (lf 12819325111) (lf 9298240002412830916708) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 90170691190816) (lf 1892579) (lf 1892579)) (lf 3424565)) (node (node (lf 1368103) (lf 126450683035692) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1130512370738184252) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 999900284157624368) (lf 1941731) (lf 1941731)) (lf 3457393))) (node (node (node (lf 1384581) (lf 918834388602028086) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 9372026953419035902006) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 7231844330904412749838) (lf 123709085573321) (lf 123709085573321)) (lf 2056419)) (node (node (lf 1812111379) (lf 963883579015348302) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552431766) (lf 1026933971449757774) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709622509769) (lf 855771900197208086) (lf 123709622509769) (lf 123709622509769)) (lf 3416479)) (node (node (lf 12684845197) (lf 1144040758250029158) (lf 12684845197) (lf 12684845197)) (node (lf 13356277955) (lf 1022420479036063758) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 7969876233336327274528) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408193)) (node (node (lf 3825541157) (lf 819754094268170292) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 15235334214) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 127555160834096) (lf 8389533805) (lf 8389533805)) (lf 3473789))) (node (node (node (lf 10403029131) (lf 1135007170716205110) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 963872580879171642) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 118756785979406) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2007221)) (node (node (lf 12147957909) (lf 1035945571099918422) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446281258) (lf 9298167937122211463254) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389402701) (lf 12751912982) (lf 8389402701) (lf 8389402701)) (lf 3162383)) (node (node (lf 157232310468622) (lf 1135006070465789996) (lf 157232310468622) (lf 157232310468622)) (node (lf 8412634141899923931268) (lf 16845553686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 7231916400593078714404) (lf 62129454243941) (lf 62129454243941)) (lf 3424599)) (node (node (lf 1400875) (lf 9298086853637220974644) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 7674521151578461880332) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 108864268189756) (lf 7584211047) (lf 7584211047)) (lf 100064618266668))))) (node (node (node (node (node (lf 548875) (lf 112159246352428) (lf 548875) (lf 548875)) (node (lf 1532075) (lf 1135006070466101300) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 6936696424625011425292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 972885284402954308) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 918836587625283642) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 1026922976333479994) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 6789077440436839301140) (lf 6107619411) (lf 6107619411)) (lf 8523800663)) (node (node (lf 5838921751) (lf 1144031962157006934) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559987) (lf 9372026971011221946454) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699579599) (lf 114359276273686) (lf 140202699579599) (lf 140202699579599)) (lf 3227925)) (node (node (lf 794657) (lf 1135007169977434156) (lf 794657) (lf 794657)) (node (lf 56630151012419) (lf 124807321747488) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454227529) (lf 7305739405685070168100) (lf 62129454227529) (lf 62129454227529)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 139646903238700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243175) (lf 837769592289312822) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 103363488743436) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 127556637229126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892722831) (lf 1135009369739460666) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025317) (lf 8412643151291691417676) (lf 134702591025317) (lf 134702591025317)) (node (lf 958485) (lf 8560027921910960783380) (lf 958485) (lf 958485)) (lf 1040507)) (node (node (lf 3825475609) (lf 139646433181701) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 1144052852273938522) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622460577) (lf 12751945754) (lf 123709622460577) (lf 123709622460577)) (lf 3309861)) (node (node (lf 88255274414891845003001860) (lf 113255738097708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1044959919931719728) (lf 4899528773) (lf 4899528773)) (node (lf 1007725) (lf 6789194543922755797030) (lf 1007725) (lf 1007725)) (lf 3408231))) (node (node (node (lf 1368199) (lf 1035926879402246196) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1135007169977729078) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 82472901722126) (lf 62127843434513) (lf 62127843434513)) (lf 958515)) (node (node (lf 11879456911) (lf 1035940073541779532) (lf 11879456911) (lf 11879456911)) (node (lf 101717107957911) (lf 9371954907919625748556) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 14899380244) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884832141422)) (node (node (lf 6107389979) (lf 1135032459349426276) (lf 6107389979) (lf 6107389979)) (node (lf 4094107697) (lf 9372081023002843512934) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280644) (lf 6936804522011184791584) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211577)) (node (node (lf 12282290339) (lf 1080987063388209196) (lf 12282290339) (lf 12282290339)) (node (lf 14564335817) (lf 12617277500) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 8560136023695180660784) (lf 2056431) (lf 2056431)) (lf 3424627))) (node (node (node (lf 1384601) (lf 100064484343862) (lf 1384601) (lf 1384601)) (node (lf 3959840787) (lf 8265060181606887161914) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556937) (lf 91268994875406) (lf 123709085556937) (lf 123709085556937)) (lf 1728691)) (node (node (lf 14161191059) (lf 1026933973798649934) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 9298167932724164952142) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 87970996813846) (lf 15101272217) (lf 15101272217)) (lf 3211529)) (node (node (lf 846764701211852940) (lf 1144046255673950320) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161633475) (lf 1022407285298987028) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 999913477223612448) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 11342766245) (lf 8264979113515059462196) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 15235481688) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 122058542874680) (lf 7315693613) (lf 7315693613)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 8926216236) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 9298167918430513791028) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 7231862344203410636812) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 122060287754328) (lf 1974511) (lf 1974511))) (node (node (lf 1155085) (lf 102263507599418) (lf 1155085) (lf 1155085)) (node (lf 93091568007182266614972436) (lf 1144016568389943354) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 6789122476433113088020) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 819738705199775878) (lf 125353251864666) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399648923) (lf 1080987063388209242) (lf 103916399648923) (lf 103916399648923)) (node (lf 139653010940110) (lf 6493974574551758274586) (lf 139653010940110) (lf 139653010940110)) (lf 3227927)) (node (node (lf 123156108083344) (lf 1008908577555300396) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 16845635616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 7231970443788607258660) (lf 16175145191) (lf 16175145191)) (lf 3490139))) (node (node (node (lf 303109) (lf 837768495797583924) (lf 303109) (lf 303109)) (node (lf 16040583345) (lf 9371783759039157452854) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297862) (lf 108861046964236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856689) (lf 127557308317776) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140973581) (lf 112156226453509) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 8412679180088710447180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 101165002326036) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2089211)) (node (node (lf 10805780631) (lf 1026943869403299936) (lf 10805780631) (lf 10805780631)) (node (lf 8389107757) (lf 9298194964217533874272) (lf 8389107757) (lf 8389107757)) (node (lf 123709957996704) (lf 999917874867535898) (lf 123709957996704) (lf 123709957996704)) (lf 3375405)) (node (node (lf 125906229436579) (lf 1135020364117164076) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 124807321944120) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 101166210285606) (lf 909387) (lf 909387)) (lf 3260777))) (node (node (node (lf 1106053) (lf 1135006071070359604) (lf 1106053) (lf 1106053)) (node (lf 7583703057) (lf 9371954895824997842998) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 7305604285601620901902) (lf 62128917192721) (lf 62128917192721)) (lf 811059)) (node (node (lf 14026940557) (lf 1135019265209892940) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 9371972922318135263308) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962077846) (lf 7231817313704694988822) (lf 999917878962077846) (lf 999917878962077846)) (lf 140203773386943)) (node (node (lf 12550627467) (lf 1144039658738401380) (lf 12550627467) (lf 12550627467)) (node (lf 1441184869865881632) (lf 1044959917515800588) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 101165807632416) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 1144039658134208556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 15235530942) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 1044939578966605872) (lf 1859755) (lf 1859755)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1026920779524898870) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 9298077849736501100602) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 103363622961166) (lf 132505178579089) (lf 132505178579089)) (lf 1024117)) (node (node (lf 12013756563) (lf 1135020364721520718) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 9298239990318203011150) (lf 12416639157) (lf 12416639157)) (node (lf 6510305357) (lf 855785094336938006) (lf 6510305357) (lf 6510305357)) (lf 3326217)) (node (node (lf 103364428988556) (lf 1144052852743716988) (lf 103364428988556) (lf 103364428988556)) (node (lf 6778593349) (lf 1022435872601735188) (lf 6778593349) (lf 6778593349)) (node (lf 128108608413863) (lf 118757993938976) (lf 128108608413863) (lf 128108608413863)) (lf 3457359)) (node (node (lf 11879653541) (lf 7896125296833490157620) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 15571116136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 114361557975096) (lf 16175177957) (lf 16175177957)) (lf 98965106622469)))) (node (node (node (node (lf 1335431) (lf 126452763508780) (lf 1335431) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 9371972909123995729972) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920480632667160590) (lf 6936768482219049484300) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718415) (lf 108864805060676) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797121270329483268) (lf 1026922978682372154) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973740197) (lf 9371954898024021098554) (lf 101716973740197) (lf 101716973740197)) (node (lf 679957) (lf 7969714097152671875092) (lf 679957) (lf 679957)) (lf 15638143161)) (node (node (lf 963870385950048390) (lf 126452897726554) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 1080989262411497562) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288977) (lf 999887088541499418) (lf 6510288977) (lf 6510288977)) (lf 3440927)) (node (node (lf 11476967587) (lf 927853678659469356) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1044959919126413348) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175145189) (lf 12752027684) (lf 16175145189) (lf 16175145189)) (lf 3514795))) (node (node (node (lf 1351813) (lf 927840488345157684) (lf 1351813) (lf 1351813)) (node (lf 12819161231) (lf 8855355989767643299894) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 6051198666989325418510) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587504)) (node (node (lf 2214731789) (lf 1008918473160097797) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 1035940071327088716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 882809990501924884) (lf 119311441748167) (lf 119311441748167)) (lf 8389500989)) (node (node (lf 12416393365) (lf 1135030260460388448) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 9372081019704308629600) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 6936714450018637217824) (lf 843875) (lf 843875)) (lf 3522861)) (node (node (lf 8412526037914533249156) (lf 1135024762163740716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 124807321976892) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 108862791794726) (lf 614443) (lf 614443)) (lf 3375473))) (node (node (node (lf 1646727) (lf 837769595174993974) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 9371972910223507357750) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085573325) (lf 6493974567954688507918) (lf 123709085573325) (lf 123709085573325)) (lf 2007267)) (node (node (lf 7674638256168252850316) (lf 1144026464464650316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855785096552530086) (lf 9372026965513663807564) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973401673) (lf 84672461881366) (lf 5973401673) (lf 5973401673)) (lf 3162371)) (node (node (lf 12684894363) (lf 1135033558861054054) (lf 12684894363) (lf 12684894363)) (node (lf 175925618933792) (lf 1022401787338113038) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 122058542678048) (lf 128108474179749) (lf 128108474179749)) (lf 3522875)) (node (node (lf 3825541159) (lf 1135039055815114796) (lf 3825541159) (lf 3825541159)) (node (lf 5302214667) (lf 15235317828) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023323630321834) (lf 114361021104176) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391869))) (node (node (node (lf 5033271307) (lf 1080963975187660854) (lf 5033271307) (lf 5033271307)) (node (lf 12550824099) (lf 8412643141396086767674) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 108861181181966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 958517)) (node (node (lf 3556974613) (lf 117656804606038) (lf 3556974613) (lf 3556974613)) (node (lf 12416622745) (lf 1080981565830021206) (lf 12416622745) (lf 12416622745)) (node (lf 8389353549) (lf 7674692293861860409366) (lf 8389353549) (lf 8389353549)) (lf 3260685)) (node (node (lf 2214780943) (lf 927840484519739436) (lf 2214780943) (lf 2214780943)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044962122311188646) (lf 7231871364596804927524) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3342673)) (node (node (lf 15637815465) (lf 8855355988668131672116) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 78074720927756) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 12752224316) (lf 15906676941) (lf 15906676941)) (lf 98964972404780)))) (node (node (node (node (lf 1597579) (lf 138546786959365) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 9372026952319524274228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945543) (lf 96766418878476) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 14899773508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1080966174210916410) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9372026955618059157562) (lf 99517816152213) (lf 99517816152213)) (node (lf 729109) (lf 6789140490831622602772) (lf 729109) (lf 729109)) (lf 134155989614776)) (node (node (lf 5972893719) (lf 138546787336197) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 1135033558256894042) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 6936804518712649908250) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178789)) (node (node (lf 1351717) (lf 1035940071326973996) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1130506871703568422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145129) (lf 108862657576996) (lf 16175145129) (lf 16175145129)) (lf 3457381))) (node (node (node (lf 319495) (lf 1008905281637974068) (lf 319495) (lf 319495)) (node (lf 1071953479747289230) (lf 8412679167994082541622) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434573) (lf 7231799294908138962958) (lf 62127843434573) (lf 62127843434573)) (lf 1085497268139327664)) (node (node (lf 5436088337) (lf 1026932874152804428) (lf 5436088337) (lf 5436088337)) (node (lf 11437512781245968695318) (lf 8412724216084984234060) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 119311441649815) (lf 107762072190996) (lf 119311441649815) (lf 119311441649815)) (lf 139105000128700)) (node (node (lf 14564139161) (lf 1035953267681312868) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866551) (lf 9372026978707803340900) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 91270202834976) (lf 1859779) (lf 1859779)) (lf 3473717)) (node (node (lf 10846928731713944436742) (lf 131948912263212) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638012103) (lf 1022431477239513148) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 8560118009296671146032) (lf 2056429) (lf 2056429)) (lf 3482023))) (node (node (node (lf 1646725) (lf 927841587722567734) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 9372080996614564446262) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 7674566188674247294990) (lf 132505178595529) (lf 132505178595529)) (lf 2056403)) (node (node (lf 1812127763) (lf 113258623877198) (lf 1812127763) (lf 1812127763)) (node (lf 855784546461073558) (lf 1080977167783510094) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 7231844335302459260950) (lf 15101272279) (lf 15101272279)) (lf 3514795)) (node (node (lf 10805747853) (lf 1135039055815114757) (lf 10805747853) (lf 10805747853)) (node (lf 13624713411) (lf 1022431474152505358) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 8560172043696106668064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 7046766629) (lf 9297978767246163886132) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 16845946950) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 999902483717783608) (lf 7584194637) (lf 7584194637)) (lf 3539325))) (node (node (node (lf 11476770955) (lf 1144014369366392837) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579237) (lf 8265105217603160948794) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609772716176) (lf 1044957168870948878) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16980549861)) (node (node (lf 810731505810817156) (lf 1080981567373705302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104750433446281242) (lf 9371954913417183887446) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1024077) (lf 107762206408726) (lf 1024077) (lf 1024077)) (lf 3211535)) (node (node (lf 157231907782670) (lf 1144013269854748716) (lf 157231907782670) (lf 157231907782670)) (node (lf 1026930679425286276) (lf 1022405086678351898) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 999895885305741348) (lf 57731273498697) (lf 57731273498697)) (lf 3473751)) (node (node (lf 3020251171) (lf 9298122882434240004148) (lf 3020251171) (lf 3020251171)) (node (lf 130306155323533) (lf 82472767504396) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 114361826410556) (lf 8523751535) (lf 8523751535)) (lf 102263507337260))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 113258757996588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 1144013269855060020) (lf 1400971) (lf 1400971)) (node (lf 1062963875027697804) (lf 7674566187574735667212) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194343) (lf 13154893892) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 927843786880041018) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 1035930175722438714) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586627) (lf 82473304375316) (lf 6107586627) (lf 6107586627)) (lf 8523800631)) (node (node (lf 84023517546404981246148614) (lf 123154228576346) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559979) (lf 9372081014206750490710) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465621446862) (lf 118757322850326) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277077)) (node (node (lf 6509830169) (lf 1144014369366392876) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 1022431475360464928) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 8560118002699601379364) (lf 62129454227497) (lf 62129454227497)) (lf 3391835))) (node (node (node (lf 1089541) (lf 139647037456428) (lf 1089541) (lf 1089541)) (node (lf 11879637135) (lf 8264979114614571089974) (lf 11879637135) (lf 11879637135)) (node (lf 122609439694991) (lf 12751831052) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074449) (lf 999917878491414608) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892706443) (lf 1144016568860000314) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 9298086866831360507980) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063285182484) (lf 90169885884436) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 1007707)) (node (node (lf 5972959257) (lf 139646903238746) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 8855464099248444571744) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958062288) (lf 107762474844186) (lf 123709958062288) (lf 123709958062288)) (lf 3162407)) (node (node (lf 88255274414894044026257412) (lf 1008919572671741996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416071) (lf 15235153968) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 8560081975002093977638) (lf 893003) (lf 893003)) (lf 3424615))) (node (node (node (lf 1630343) (lf 1080962875541815348) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 1144014369366687798) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192781) (lf 6493947546356924235790) (lf 62128917192781) (lf 62128917192781)) (lf 974947)) (node (node (lf 14026940559) (lf 1080976068271767557) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091751) (lf 8486529206778466173004) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917878962176198) (lf 6493947550754970746902) (lf 999917878962176198) (lf 999917878962176198)) (lf 210015244730486)) (node (node (lf 50031738707987) (lf 1135032458745249799) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094107681) (lf 9372081028500401651824) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280612) (lf 855785095008026656) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113)) (node (node (lf 15503515811) (lf 1135030259721961516) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 15235252284) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 103365904662576) (lf 1958091) (lf 1958091)) (lf 3506547))) (node (node (node (lf 1646745) (lf 100064618561590) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 8412634134196832010298) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 96766553096206) (lf 132505178579145) (lf 132505178579145)) (lf 1126034062429536434)) (node (node (lf 10403111059) (lf 1035941173053407310) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 9371954909019137376334) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905540248) (lf 7305658333195195957270) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227913)) (node (node (lf 87971266199692) (lf 1144046255204073479) (lf 87971266199692) (lf 87971266199692)) (node (lf 8338874188302428700867) (lf 1022418280415428628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 8560226086891635212320) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)) (node (node (lf 11879653543) (lf 8412553066105004310580) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 16846094424) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 1044939579503476792) (lf 8389501005) (lf 8389501005)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 9060433964) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 9371954894725486215220) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 999889286625263628) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 14497071192) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652990688889487364) (lf 102263641817146) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025196665124454420) (lf 8412724206189379584058) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117661905731730) (lf 6936696429023057936404) (lf 117661905731730) (lf 117661905731730)) (lf 16443580633)) (node (node (lf 963853893275631750) (lf 125353386082394) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399583387) (lf 1135030259721961562) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144037465621446862) (lf 855771900465643546) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277079)) (node (node (lf 2617548835) (lf 1026922976333217836) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 1022418281489170468) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 999902482375606308) (lf 132506789404873) (lf 132506789404873)) (lf 3539291))) (node (node (node (lf 565253) (lf 918833288956182580) (lf 565253) (lf 565253)) (node (lf 16040468623) (lf 918834385582129206) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 999913475881435148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057660081) (lf 14899937368) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731791) (lf 112159112249420) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 9298122895628379537484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 855787293226008596) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2056379)) (node (node (lf 12416393367) (lf 1035951068658057312) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 9371981940512506298464) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976446263456) (lf 14899429402) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391789)) (node (node (lf 125906229469349) (lf 117653784674348) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 122058139525176) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 103365233573926) (lf 909355) (lf 909355)) (lf 3391851))) (node (node (node (lf 1187975) (lf 1135006071204577332) (lf 1187975) (lf 1187975)) (node (lf 11216124826914660876304) (lf 8486529194683838267446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 7674539167076483022862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 679987)) (node (node (lf 11879587985) (lf 1135019264605519879) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 9298194953222417596492) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917328870719638) (lf 7305604289999667413014) (lf 999917328870719638) (lf 999917328870719638)) (lf 140204511707358)) (node (node (lf 102264984453258) (lf 1080990363332509798) (lf 102264984453258) (lf 102264984453258)) (node (lf 175925887434800) (lf 15234859020) (lf 175925887434800) (lf 175925887434800)) (node (lf 130307766132933) (lf 999902482107170848) (lf 130307766132933) (lf 130307766132933)) (lf 3440955)) (node (node (lf 1384489) (lf 1080990361923141676) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 16846143678) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 12752126000) (lf 2056395) (lf 2056395)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 1035927978779656246) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 9371864826031473524794) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 122058542530574) (lf 132506252353737) (lf 132506252353737)) (lf 8389566517)) (node (node (lf 14161240211) (lf 1135020364855738446) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 9372081009808703979598) (lf 12416639145) (lf 12416639145)) (node (lf 8389402715) (lf 7969822184643240591382) (lf 8389402715) (lf 8389402715)) (lf 3178765)) (node (node (lf 103364831641740) (lf 1144052852877934716) (lf 103364831641740) (lf 103364831641740)) (node (lf 6778626117) (lf 15234924564) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 14899478560) (lf 131407143297191) (lf 131407143297191)) (lf 3490127)) (node (node (lf 12416524453) (lf 918833286070501428) (lf 12416524453) (lf 12416524453)) (node (lf 5436448781) (lf 16846225512) (lf 5436448781) (lf 5436448781)) (node (lf 16980517101) (lf 14899675192) (lf 16980517101) (lf 16980517101)) (lf 100064618266629)))) (node (node (node (node (lf 1597575) (lf 126452897726508) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 9298194940028278063156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300615) (lf 855780695619272716) (lf 114912858300615) (lf 114912858300615)) (node (lf 2089199) (lf 999913479639531588) (lf 2089199) (lf 2089199))) (node (node (lf 13758472331) (lf 1035930177802911802) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 9298185936127558189114) (lf 101716973740181) (lf 101716973740181)) (node (lf 5570600981) (lf 87970862596116) (lf 5570600981) (lf 5570600981)) (lf 16376463576)) (node (node (lf 1677910037) (lf 131948912263173) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1135032458745249882) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 87971265249306) (lf 6510288929) (lf 6510288929)) (lf 3490079)) (node (node (lf 12013838499) (lf 963882476215304236) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 15235055652) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 7305793448880598712356) (lf 15638241481) (lf 15638241481)) (lf 3375461))) (node (node (node (lf 1613957) (lf 963869285364187188) (lf 1613957) (lf 1613957)) (node (lf 16040583311) (lf 9298077847537477845046) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 81373390077966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8892402629997261095088)) (node (node (lf 3288473613) (lf 1008918473160097799) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1080976068271882316) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 972881983049498644) (lf 119311441748119) (lf 119311441748119)) (lf 14020088513050675347516)) (node (node (lf 14563877013) (lf 1144037459580928096) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 9298194966416557129828) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 855774099891585056) (lf 811043) (lf 811043)) (lf 3309873)) (node (node (lf 1026919682161262724) (lf 123151745499180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 1022424880169648188) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 114360350015526) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408241))) (node (node (node (lf 1187973) (lf 837769595309211702) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 9371981917422762115126) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 6936696425724523053070) (lf 132505178595533) (lf 132505178595533)) (lf 2007251)) (node (node (lf 1204243) (lf 1144026463994478599) (lf 1204243) (lf 1204243)) (node (lf 855785096552530070) (lf 9372081008709192351820) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 5973401625) (lf 6493974572352735019030) (lf 5973401625) (lf 5973401625)) (lf 3195139)) (node (node (lf 10403094669) (lf 1135033558995271782) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 1022405085873045518) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 12751994912) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935)) (node (node (lf 7046766631) (lf 1144046255204073516) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 16845930564) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 118759067680816) (lf 1941613) (lf 1941613)) (lf 3416479))) (node (node (node (lf 1812062219) (lf 1135007169977434117) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 8855364999165921312826) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 114358739402766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2072821)) (node (node (lf 10182836929063844724740) (lf 1026938371710943318) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 833265998702641304) (lf 1135024762163773526) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794701) (lf 103364159832086) (lf 794701) (lf 794701)) (lf 3293453)) (node (node (lf 1812127759) (lf 98962086723628) (lf 1812127759) (lf 1812127759)) (node (lf 125907840344261) (lf 1022420479572934678) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071983720075411622) (lf 8560036937906308562980) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490133)) (node (node (lf 15637881001) (lf 9298077846437966217268) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 6051198665889813790732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 999906882032795708) (lf 16980484301) (lf 16980484301)) (lf 98965106622508)))) (node (node (node (node (lf 1335443) (lf 138547391594540) (lf 1335443) (lf 1335443)) (node (lf 11879669927) (lf 9372080995515052818484) (lf 11879669927) (lf 11879669927)) (node (lf 114912858267791) (lf 6936804511016068513804) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 127556503011396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301739535) (lf 1135009369000722437) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447589) (lf 9372080998813587701818) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973254165) (lf 855774099086278676) (lf 5973254165) (lf 5973254165)) (lf 15571026104)) (node (node (lf 2214797333) (lf 138547391594586) (lf 2214797333) (lf 2214797333)) (node (lf 4094124085) (lf 1144040757645852762) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 855785094605373466) (lf 123710025179345) (lf 123710025179345)) (lf 3195173)) (node (node (lf 55528894308389) (lf 1080976068271767596) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 15235072038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 114360215797796) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506533))) (node (node (node (lf 581639) (lf 1026919680013271092) (lf 581639) (lf 581639)) (node (lf 1071961176731369614) (lf 1008906378532306998) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523155985) (lf 7305586271203111387150) (lf 44535523155985) (lf 44535523155985)) (lf 974965)) (node (node (lf 5436219409) (lf 1026932871938015239) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 8486511192379956658252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 108861583835156) (lf 122609976631495) (lf 122609976631495)) (lf 139105000063164)) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 9372081021903331885156) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 7674638256163890004000) (lf 1859747) (lf 1859747)) (lf 3522869)) (node (node (lf 10847144912192706764806) (lf 138546787336236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14027399365) (lf 1022435875286089788) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 101166881374256) (lf 1941707) (lf 1941707)) (lf 3539313))) (node (node (node (lf 1253521) (lf 927841587856785462) (lf 1253521) (lf 1253521)) (node (lf 3691405347) (lf 7600977394952135344186) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353743) (lf 999887087736193038) (lf 132506252353743) (lf 132506252353743)) (lf 2056371)) (node (node (lf 10134659219) (lf 113258758094926) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1135020364117262414) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 7674566193072293806102) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 12684894357) (lf 1135039056419192944) (lf 12684894357) (lf 12684894357)) (node (lf 14161584323) (lf 124809469083662) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 107762877497376) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 3825606697) (lf 7527109350565335220276) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 124809469624400) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 8560136028093227171896) (lf 7584194605) (lf 7584194605)) (lf 3359103))) (node (node (node (lf 13624254603) (lf 1144014369836744758) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579221) (lf 8855401027962940342330) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 14899331086) (lf 1728595) (lf 1728595)) (lf 16980549813)) (node (node (lf 1237015) (lf 1135024762163740677) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446215706) (lf 9298185951520720978006) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025162959) (lf 999907978994302998) (lf 123710025162959) (lf 123710025162959)) (lf 3244303)) (node (node (lf 1318945) (lf 918834384642424876) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1022431474957811738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 96768029491236) (lf 57731273498665) (lf 57731273498665)) (lf 3490135)) (node (node (lf 3959791659) (lf 1008905279020679220) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 6051252709085342334988) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 118759872987196) (lf 7584211023) (lf 7584211023)) (lf 102263641554988))))) (node (node (node (node (node (lf 1138821) (lf 117656670355500) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 8412724202890844700724) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 87970325725196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114734831) (lf 13289111622) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624369291) (lf 963872583899070522) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 1080966172667232314) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586579) (lf 84672327663636) (lf 6107586579) (lf 6107586579)) (lf 7986798679)) (node (node (lf 118209782161559) (lf 123154362794074) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 1026943867054456922) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269340878) (lf 14899396630) (lf 123160269340878) (lf 123160269340878)) (lf 3162391)) (node (node (lf 15100813465) (lf 918836583665713196) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 1044959918857977888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 101166076067876) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440987))) (node (node (node (lf 106501) (lf 819754097153851444) (lf 106501) (lf 106501)) (node (lf 16040468647) (lf 8412553067204515938358) (lf 16040468647) (lf 16040468647)) (node (lf 122609439662223) (lf 999906878811570188) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507191877809) (lf 118761215164496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927820697673220230) (lf 927853682484691020) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996881045) (lf 963882476483821644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 855780696156143636) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 5973155865) (lf 139647037456474) (lf 5973155865) (lf 5973155865)) (node (lf 4094074925) (lf 9298185957018279116896) (lf 4094074925) (lf 4094074925)) (node (lf 1013431976446263456) (lf 108861986488346) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227943)) (node (node (lf 88255274414894044227608580) (lf 1026933971449659436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286983) (lf 16845766704) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 96768163708966) (lf 892971) (lf 892971)) (lf 3457383))) (node (node (node (lf 335889) (lf 1080962875676033076) (lf 335889) (lf 335889)) (node (lf 3288702993) (lf 8412724203990356328502) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 855768601125404686) (lf 53331750395921) (lf 53331750395921)) (lf 974931)) (node (node (lf 10805715085) (lf 1080976069681348684) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 8855464088253328293964) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917878962176150) (lf 6936669408524805292054) (lf 999917878962176150) (lf 999917878962176150)) (lf 210015244730478)) (node (node (lf 50031738707979) (lf 1135032459483644004) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094042145) (lf 1022420478901846028) (lf 4094042145) (lf 4094042145)) (node (lf 107598382910851810972958756) (lf 7969822190140798730272) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3309881)) (node (node (lf 127005875298467) (lf 1144037459110920236) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143177) (lf 12617474108) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 936853187909517360) (lf 1958059) (lf 1958059)) (lf 3539315))) (node (node (node (lf 1646761) (lf 1008906381015384118) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 8486421110491804434490) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 855785093800067086) (lf 132506252353741) (lf 132506252353741)) (lf 2007157)) (node (node (lf 12013723795) (lf 1080977169327194190) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 9298185947122674466894) (lf 3825639449) (lf 3825639449)) (node (lf 12765696388194831515674) (lf 91269531746326) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681)) (node (node (lf 103364831690900) (lf 1144046255808168048) (lf 103364831690900) (lf 103364831690900)) (node (lf 1613893) (lf 1022420479438716948) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 114359947362336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408207)) (node (node (lf 12416524455) (lf 9297996781644673400884) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 1859806) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 12752191544) (lf 8389500973) (lf 8389500973)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 123154228576300) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 8486529193584326639668) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758551622) (lf 90169349013516) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 1818814) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797105876965343236) (lf 1008908580038639674) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025198314593222676) (lf 8855446063959214129210) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973368901) (lf 7231844334202947633172) (lf 5973368901) (lf 5973368901)) (lf 16443580601)) (node (node (lf 7896026202252887867526) (lf 126450683035653) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276715) (lf 1144037459110920282) (lf 105015911276715) (lf 105015911276715)) (node (lf 139652943757518) (lf 7231844337501482516506) (lf 139652943757518) (lf 139652943757518)) (lf 3359007)) (node (node (lf 87650737709102135901454371) (lf 1135009369000722476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486189767) (lf 1022420480512458788) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 103365099356196) (lf 15638257865) (lf 15638257865)) (lf 3318163))) (node (node (node (lf 1155205) (lf 918833285130780679) (lf 1155205) (lf 1155205)) (node (lf 12819194023) (lf 8265060179407863906358) (lf 12819194023) (lf 12819194023)) (node (lf 8781587041621250719886) (lf 114358605185036) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132506789224625) (lf 15571075176) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 112156226453511) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 1008918473160212556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 999902481301864468) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072701)) (node (node (lf 14563877015) (lf 1080987064931844192) (lf 14563877015) (lf 14563877015)) (node (lf 12685107381) (lf 9298240000213807661152) (lf 12685107381) (lf 12685107381)) (node (lf 123709555343520) (lf 127553684439066) (lf 123709555343520) (lf 123709555343520)) (lf 3440941)) (node (node (lf 810740302977712260) (lf 1008923970718318636) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 15235219512) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 122058542727206) (lf 811083) (lf 811083)) (lf 3457387))) (node (node (node (lf 1253511) (lf 1144013270325116980) (lf 1253511) (lf 1253511)) (node (lf 16174686377) (lf 8855464076158700388406) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298454544) (lf 84671925010446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 111830139851395718072385586)) (node (node (lf 14027071633) (lf 1135019265344110668) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 9371981929517390020684) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 7674539171474529533974) (lf 1777753) (lf 1777753)) (lf 140204511707326)) (node (node (lf 10805797013) (lf 1080990363466727526) (lf 10805797013) (lf 10805797013)) (node (lf 175925887434784) (lf 16845471756) (lf 175925887434784) (lf 175925887434784)) (node (lf 130307766132901) (lf 103364830920736) (lf 130307766132901) (lf 130307766132901)) (lf 3473723)) (node (node (lf 2751782949) (lf 1135033558256893996) (lf 2751782949) (lf 2751782949)) (node (lf 5302214723) (lf 127558584090728) (lf 5302214723) (lf 5302214723)) (node (lf 2056363) (lf 107763951239216) (lf 2056363) (lf 2056363)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 1035927978913873974) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 927843783860142138) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353681) (lf 12751847438) (lf 132506252353681) (lf 132506252353681)) (lf 958565)) (node (node (lf 7748434236364146507923) (lf 1144027564110495822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 1008923970718351446) (lf 12416639129) (lf 12416639129)) (node (lf 745549) (lf 999900282412793878) (lf 745549) (lf 745549)) (lf 3195149)) (node (node (lf 2214813719) (lf 837768490630152236) (lf 2214813719) (lf 2214813719)) (node (lf 97926681079912863791333380) (lf 16845537300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166999238) (lf 127554087092256) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3211601)) (node (node (lf 15637749925) (lf 8265060178308352278580) (lf 15637749925) (lf 15637749925)) (node (lf 5167947789) (lf 5682236762817187397644) (lf 5167947789) (lf 5167947789)) (node (lf 16175177933) (lf 127555697705016) (lf 16175177933) (lf 16175177933)) (lf 138547525812229)))) (node (node (node (node (lf 1204363) (lf 131950321729580) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 9371981916323250487348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945547) (lf 7674638245168773726220) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958095) (lf 114362363281476) (lf 1958095) (lf 1958095))) (node (node (lf 13758505101) (lf 1035930177937129530) (lf 13758505101) (lf 13758505101)) (node (lf 103915996995749) (lf 9298194943326812946490) (lf 103915996995749) (lf 103915996995749)) (node (lf 729157) (lf 6125057704176870785044) (lf 729157) (lf 729157)) (lf 16376463544)) (node (node (lf 2214797335) (lf 131950321729626) (lf 2214797335) (lf 2214797335)) (node (lf 9224218816401005428890) (lf 1144039658134208602) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510223393) (lf 90170288537626) (lf 6510223393) (lf 6510223393)) (lf 3522847)) (node (node (lf 12013854883) (lf 112156226453548) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 16845668388) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 8560172045895129923620) (lf 15638241449) (lf 15638241449)) (lf 3391845))) (node (node (node (lf 122887) (lf 98964972716084) (lf 122887) (lf 122887)) (node (lf 855780697633505422) (lf 8412643139197063512118) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 6493929531958414721038) (lf 1712209) (lf 1712209)) (lf 1085498367919390896)) (node (node (lf 5435957261) (lf 1008918475777507404) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1135019264605634636) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 122058542579732) (lf 122610110881991) (lf 122610110881991)) (lf 139105000128748)) (node (node (lf 12416458905) (lf 1144037459715145824) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 9371981942711529554020) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 7231862355198526914592) (lf 1876195) (lf 1876195)) (lf 3375413)) (node (node (lf 1026919682362613892) (lf 125351037190188) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399367) (lf 1022425979681292348) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 14899527718) (lf 1958125) (lf 1958125)) (lf 3441009))) (node (node (node (lf 1253509) (lf 918834388467810358) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 9298239977124063477814) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 855771899660337166) (lf 114912858316945) (lf 114912858316945)) (lf 2007219)) (node (node (lf 1543675923) (lf 1144026464598868044) (lf 1543675923) (lf 1543675923)) (node (lf 828762948696850582) (lf 1008919572671840334) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691792317210438467608) (lf 6789122477532624715798) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227907)) (node (node (lf 12684845205) (lf 1144040758115811430) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1022408384407977998) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 7674728328156437577760) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375425)) (node (node (lf 3288670245) (lf 1144052852273938476) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 124809469542470) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 14899609648) (lf 7584194661) (lf 7584194661)) (lf 3441021))) (node (node (node (lf 9597722763) (lf 1135007170581987382) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 9298086856935755857978) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966672) (lf 999917874062229518) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007269)) (node (node (lf 12147925139) (lf 1026938371845161046) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 1144031961552732246) (lf 1531963) (lf 1531963)) (node (lf 1024097) (lf 122058542596118) (lf 1024097) (lf 1024097)) (lf 3326221)) (node (node (lf 157232310468630) (lf 1008905279020367916) (lf 157232310468630) (lf 157232310468630)) (node (lf 918844288368394372) (lf 15234940950) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 855780697229885476) (lf 1908841) (lf 1908841)) (lf 3408215)) (node (node (lf 8560118009301034123428) (lf 9371864822732938641460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323589) (lf 81373255860236) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366860) (lf 107764756545596) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 100064484048940)))) (node (node (node (node (lf 1597587) (lf 138546786959367) (lf 1597587) (lf 1597587)) (node (lf 12819243179) (lf 7527109351664846848054) (lf 12819243179) (lf 12819243179)) (node (lf 131406606508239) (lf 855787292689137676) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992432) (lf 114362497499206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 1135009369605242938) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447573) (lf 927853679464792140) (lf 103916265447573) (lf 103916265447573)) (node (lf 958533) (lf 7231862348601457147924) (lf 958533) (lf 958533)) (lf 2056315)) (node (node (lf 3825410069) (lf 138546787336199) (lf 3825410069) (lf 3825410069)) (node (lf 4094124077) (lf 1135039055815114842) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 103364428267546) (lf 123710025179297) (lf 123710025179297)) (lf 3227941)) (node (node (lf 55528894341157) (lf 1135019264605519916) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 16845684774) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 8560262117887677497380) (lf 909421) (lf 909421)) (lf 3539301))) (node (node (node (lf 1171591) (lf 1026919677798285319) (lf 1171591) (lf 1171591)) (node (lf 1071961176731336846) (lf 1026920777310224438) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 7674521152677973508110) (lf 62128917192783) (lf 62128917192783)) (lf 958563)) (node (node (lf 9731956877) (lf 1026932874287022156) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091763) (lf 8855446073854818779212) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631447) (lf 114359142055956) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 6107127827) (lf 1080989263955099748) (lf 6107127827) (lf 6107127827)) (node (lf 17114325175) (lf 9298240003512342544486) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 999895885037305888) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 12282306727) (lf 139646433181740) (lf 12282306727) (lf 12282306727)) (node (lf 14564270277) (lf 1044959920737026108) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 855787295105056816) (lf 1941675) (lf 1941675)) (lf 3359091))) (node (node (node (lf 1384593) (lf 963870384741597238) (lf 1384593) (lf 1384593)) (node (lf 3691405331) (lf 7896125300132025040954) (lf 3691405331) (lf 3691405331)) (node (lf 123709085573265) (lf 87970459942926) (lf 123709085573265) (lf 123709085573265)) (lf 1859795)) (node (node (lf 10403094675) (lf 1008919575289135182) (lf 10403094675) (lf 10403094675)) (node (lf 3825655861) (lf 8412724217184495861838) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 7969714098252183502870) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 12684894349) (lf 1135039056553410672) (lf 12684894349) (lf 12684894349)) (node (lf 13624729795) (lf 15234875406) (lf 13624729795) (lf 13624729795)) (node (lf 65427989127239) (lf 999907979665391648) (lf 65427989127239) (lf 65427989127239)) (lf 3227973)) (node (node (lf 7046832169) (lf 7600896326860307644468) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 15235416144) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 103366441533496) (lf 8389501029) (lf 8389501029)) (lf 3383707))) (node (node (node (lf 10403045515) (lf 1144014369366392839) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 9298122885732774887482) (lf 33538930286629) (lf 33538930286629)) (node (lf 712787) (lf 127552879132686) (lf 712787) (lf 712787)) (lf 16443547829)) (node (node (lf 3691192343) (lf 1135024762768031830) (lf 3691192343) (lf 3691192343)) (node (lf 94905178115550791936065562) (lf 9371972927815693402198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 108861718052886) (lf 140202833862871) (lf 140202833862871)) (lf 3178773)) (node (node (lf 270361) (lf 100061598367788) (lf 270361) (lf 270361)) (node (lf 1026932878649892996) (lf 15234973722) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 855785095276462116) (lf 62129454243913) (lf 62129454243913)) (lf 3227993)) (node (node (lf 3020251147) (lf 1026919677798596660) (lf 3020251147) (lf 3020251147)) (node (lf 1062963875027697860) (lf 6493974566855176880140) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735143) (lf 14899707964) (lf 8523735143) (lf 8523735143)) (lf 112155286667269))))))
set_option maxRecDepth 524288 in
private def p28514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a474280450ae22e6c4aa4897912e2ee6019803517da2e5c2a08bd4912f0344328869703e2090c5c080691d0a170c32c8571008a19a42ef86510d2e0b7434f86ad1736225c190834d0f221ad25cdcbed173e158c5ed49479e9219642e18651128e3cdc79e85930c6618c42aa869703e2034401a80691d0a2e6c3568bc906560c843fe4b9b8b8619642b880450d5a25544518b9b063e20825cdcbc11736158c5dc4f498b8619442cc86311e8f0f0c34a4f45819e01a279ec9470d5a3cf45e4832b0642263279ec9470d5a2a544e4831f17913cde4a386ad0ca22e045e48f370d322ec409c834517153cde2c982f31e6e2a5418e8a109e6f0bcc2c98f3186520c844f24b818ca21a5409d8696928f194479886991e8a251c09c8b8a928f3d143288f310d2e16642cd8b81128e2e2c79e8f369e4f3c9c5f44f378b9a170c31b8be11e6e03340348e7f007e2f6c2178b61081a238a7a2c6511e621a5c2c585990b361a645c089470b862ec47a38f490c6e2f847a584db1e893d2e79b85cd0b863d2c0348e7f007e24ec47b8bdb085e0e144714f4b81922d3c5f085cd080a0fb42788ab09e9318bc1a48ba69e7b13c427b8f3d12153d1e3288f310d2e166434c8b81128e015c27184df026a2dbc7a48f4708aa0dfc2508bd49e8f1aac7a34f499e8a2f827a3c50517d13d1628b84f1160d242e486890b00d13d0e494892b00d13d0638e86e29e7f392439f4f3d88d611bc55d84f3160d3ce679c86e49e771dfc79cc7c90ee13cde5f085cd006a00bc2018bd5169e0fac45d4f359cfa2f42799c5cf0b863a14034803f048139f63558e7c8e3f1f2438f4f259292252c0344b818d5a3c9419b494786361aac34f85cd0d5a194459e8b15152a050c5c081591e621a5c34c85770b3616642c58b350bfe1a044a386c9080a1f8456487d5079a1e143a584e70c9a0bea798cbd10d561ab41a082eb066d3cbe062806897031ab454a8b1502862e024a3c94715ce117422a8b2709d62b224a3c6810bfe14cc4a389430d921f943dd87a71df62bf426f806908d613bc5644f2d9c760d32795c7e51e1a3bea794c13b00d13c9e22a85049e4b196433c85930d2e0a742ab4f238c1608f2790c119024e12b278dc2fd1e36139a78fc2db05a60394096810c9e3b09d41398ec49d9b1aac30a8ecc9e371d4c3ae878c9dfb1a2c77e4f19819a062a78bc7cb0ef13c563c9876c9e2704ec0f88f1181a201a2787c75d0ea53c363dd87a69e170e5c2b74f098fba1d24783c6a30d86192417c4f059cb21f42755c6a71d553c0e068847b00ce094a780c38517b13bfe06180a69dfb040c15e4efb870a159277cc455085d3bde1ec83fe9deb0f0403446e78dce01223a3c78f0e8d3bce24184ac8dbf1b7c39547af8bde18c22dac7af0b693bc630386cc9ddf1a8434186c49c17126c70546d98db21f4a776c6df0fa21ad2775c2030ba53ba60e485709dcf1d5c1a84ee58fbe1e0a771c6a30d8d3b861cb8e329dbf180c3634edd86a21e463e987d50eb11b6e36d87909db703940894ed98bf6399a76bc4d109593b561f083df00453b4e7568ed18d461a042ff86c28ad314cc2b44ecf8a72183c1cb85749d9b0cf43674ecb867e1b3a764c46707c51e2e36d878a9d8f1f543c24ec587ba0f6c011447788ee1e12761c5dd0fba1b7c3d98ec18492187a3d2c7a50fc53afe29d853d00453af634186c09d7717d435e4eb98fa61f543da4d7f83c2076c6bf4eb79c721eca75ac103095d3ace2fd86c09d6309243114eaf8a6e19ec2f885569d5b3a8c3ee47a58f961e923d6c7ad0b691dee3d387bb0ef53aae12d82f89d5304bc0854ea788fe12aa360c6a30d813a9624183d109cd3a8e3ef87d09d4318440e54e9f81ba03ea373c7b10dcd3a76138866501d20b5274dc35907353a6601981e3032206ca159c2c705e90aa615486570565038e07180e10cc93a5e13383149d2b198c2624e938a4218da748c4b10cc93a3e076848c9d1b00c409980689d0315ac1dd8e808adb14e42b685d29d1706440d84e898cf20ab26b2c04506be0f641cc4d5b9d12356c1d58d649d130ecc1d78d569d0f0f642e94e8180863a02742c04303ce01a2741c615068132360aa815919193a060e58021073912f625e86649cff01141dd80689adf35bc30d8d669cfb1ab41a04e7b8a721aac3324e798cf20ac273bc14f02a60ac273ac29d05e939ce0ad815f05611c763e7871c9cdf078c7374e71826e062a737c0430322072a3b1c7cd0ec539b62948525030e0624735c46300d139a635485f10cf61ae2733c6a30d0a1b22732c3c500d1398e3e886df0e921efc17c85b10c9d39862d085a70c9e0be472fc7c30f961d3272ec05d09c9396e30b84349cb31f7c3a444778db21f82238c47100c211da722c5310ce2178c7224e5784ce0ac272ac5370aa91d6e3f483510dbb1b743ad4e53877e1a52728c1430601393e33a86bb8d521aea726c10302ed391e1b98022865b19b42f3832d0d69390e3518e470dbe1f44721874b0db21f8436286c70c7a167c35a4e4385f6190c7214e4b8fc239263ea874a9c8f1a8c3a487dd05f619243624e45833e152a721c2fd0b4e1ad2720c5b50fc21eb63ea87ac9c7f0d641da867706f538f6352814305f938ee3ab8e398fbe1f7271bc6850d8938d636d87e69c6714e430881c90ae938c602e806304a5) (q (ReplayFast.packedGroup 6 0x2dbc07980490dc61f3c3778d7306da232c047846717fa060c4984d73806600d46b98d970ac63652650c6070d9d325e4a980350af60dac70e46f997ca254c5c58679109600d45a78943005e00cc255860b0c6618c411182250d9e20744b5819f192e318437c8b79815a02ac5fe46f98cf2212c01a8b4f12861fc43728035169e250c3f88033013e102c5bc8d9108ce0db446546e5806200bc0128033006a1bf437c87c90f9a1b94376804901e62fd464f836d011d325e01980350af60dac6cb4be5979a21dc0e48bda97c3251c4b54bcd971600d45a78bcd12852f6e3028570979b0ad433c884b00ae00cc01a805905be0bd46f78d870a8237a25c5c4ab171625ac77886070d2a18c428e8bb1926213a448e4b9f9cb21d5a5c5cb8b11d61824318845d08aa232c27a8930972f136c34a4b8b971624c430186a3173e18144a986810d921f8c3e587790d2a136c5cb8bb0973f2e2c49886030c6210dc23388cb07962e7c20787690f961de434a8bb1899e136c47f86831d4d2e7e1c086950ade136c4a98b97870a23fa5c5c40b0a22182c3188b7980aa016c4a3847296df00c40198ca31942158c64b4b4f8a6e2d3a4a3c4550d7e251a5a7c6770b2615524a3c93100ae01540c588ad8a16225e0c18d6c8d3f249427988d2895712ac01780350b9a101c34f84fb09de24723d3c7bb0f351dfe5d38b97041a2d3a34fc8cb09e222b22b2c7c90dca0122227c44f1e720122255cb6f0ca23d2444b859b0b861e9c31b89470aca12ac5cf858b0aee1a7c32e861917161dfc349825100d204d45e68b7917612f560248f4103412f3633485df0a620abc156819b0636151435a8b818f321f2c3eb4b798d5a0cdc1a28bc88eff2f843288b9f171602ec34c8be50762049428c844f0ee21f243bf84d7094e2de41ce83591ead2de625386ab0b9a170c5ed84a916f22fa40968069018610bc2874b6f8ca23d2444b859b0b861e9c31b89470aca12ac5cf858b0c32102c5f08b8b01762f3434c8be5024a14645ea839f16de030c03482ef17012f565f08be50762102c32d84a709ae1dfc3e4877108a22f545b784c901863a6e096806897ab0f941cd8e9b00362f541f58b4f019202625e6cbcd09be01a40618b6f096e2fa25e6c40b0d560e7c5b780c300d22fa4271850497730bbc0344b9f9736219434c47078f9a1c1a5c0c6ab0d5a143c1a08bcc90df138c0344865826e2e02255c5c30b1615dc29885cd007e011421784ab0d2621945b7886e8f831f543e0864e96df2f845ed840d16c121be32d8041008a132446c8be509522f6a432c04116f112ae2e6803f0b860114217804300821aac32e86510d320b5c2558b7910ca0adc5d8486580862e7a255c4cf11022194437885d0bfe2dbc26d886109060e142554b6f89da21a23d3c947112e3d247ad86511e961a64317858b0b3614fc5f28bb900d23a341778b6f0f4e072c010837b093a2f52380c7cf0e013d862788b0e9eb73d244a388971e9611ac29f8f5b17c93d7e024808d1ebb3cdc3714f5b86fe3d5e24b8bd49e9718bc3498f57019e2ec47a58ba69eaf1a4c317859b1ead3d6627984ed116d3d5e5d88ba7177201a409c8f4b86922e2a793c4fb155d2ee62e1803f0b9e3d2a2b2c8970b363d2435585cf0b8619442b2863717721a647a68f511eae01a426f8f271ea93d5e2358f559eaa13a42778ac09eab2c3427a8ab69ea70e7421a4f5189c63d3e23780689e9b00fc7a5c04304753cf6340868914b53cd615d87e31e571f2c3a04bb9912e15942cd8f491e6a2ee47954f358b86159431b80c50b9e2f4479a82c504753cae2e785c300d23a1401f823a97831f2c3e1864e97730bbc79a4b918f921dfa50ac7cd0df11e9e35585cf0b861ab43a5c3410471159644b858b0b3615dc4a38f490ca218bc5dc869917823cac179812d05de14fc0db874b17a208a42b2474b8d5a0cdc4e78a970f4e28522b2c5310d3e196c2e685c30d5a159479e874b1721159634085ff0aca132279ec6810bfe10bc2b2c3810d921e942b24b918d5a0cdc53f89fb13661e9e18e8b908e971a042ff86c90fca1f843dd87d50f4e1d2c77d8a77135628e4799c1fd063e3aaa795c59b0b16194434c8bc10c5e15dc298869f0cb617342e182511e6601a473f822900822554264842f0bfe1a04795890097831aac4b686ad153a14fc128806913ae0bcc18f8337036e28745c8c19f17212ee644b859b17723d24355896d1e7a2fa45e0806909be3d2a255c68709561dec2b24f4b8d5614225e0cbb90d563cf47a488970b3625b402e8bc109c93cf67a488970b361aac5dc896d0c5e138c03480c90d562c8c2e6840517db13bc56a4bb9912e18bc2c5859b0aee251c29f85311e92173430c8bed0a22138c26d8bb91e7a1a0c34f85cd0b8600fc0228955085e17fc795c6c91e5623b279ec06901520324061840506fe2f845a78b6117aa009c1f6806d07561144047876f8ede3cde3e786ee977324045dc4bed9e6e24845f64f37912e1a4c2c5859b0aee251c2988f490d3e197435684e915222cac2ff86811e6e137c0978af9090619bc36487e50fc61eec3e587a70f86159c32781b904b60b5c5244f3792662ee25f6cf49112e2fa42cd86ab0a122f0626f8bb984a201a25cdc139170303340344897928e3d2432c85c30ca218cc3188697170207c406888971772) (ReplayFast.packedGroup 6 0xd45a78b8b12161f4e3c18e1d10263ccc44a47c38fba00943a086c70f06234c19b8d871be51d0601286c70f06234c3508035169e015c02a802f0066016402d84ab10522f945e68ef10e82224443588111e661d243a987df0eba1d5c3c688f51e86062c3e14741804a1b1c2558035169e234c4148be50f061a8402b8055005e00cc2ef86690e8214440c586b50fa21f4c3ef87d50e921d6440387c30ff6096c17d81431015201e01780330fee1f0e0c18d3506a20834603478386560c843fd4741804a1b1c2558035169e234c4148be5179a3284778860b0e82087c0048007029a2ff4018802f1d2605923a0c0250d8e12ac01a8b4f11a620a45f28bcd1de2182c3a086610ba630cc3e18bfc8e831a845f287830cf200c401982af05ba201c27887408f8714040178007001a00d43e1840907c52ff602b805510cf00c4017818b02c91d06482888b09fe096c79988f10e9a1a2c08187cb0e820aea403c7fb101e096c27f880710161a2c081814305763cfc17d478390a61fdc43381fd09fe140442f885b0f06218a5e6c6a1006a2d3c4528949104621f419085df0cd22f32414c60b0d4220f441487f3109e177c33483211d96209c5e6cbfd1e651e0e1e8814309063c6a363cea5004a12ac4698ecd179a080c76986a1006a2d3c41e86690bbe1ad43e887df0fba1e0c6c38ee91bde16ac3634ee980ae016432b826d05ea1a5c768858b108137be18c813d106e1b1432384e69b0f3b44420890b8a7237ba469c279004a0ca448588d3066e2f12469c90b0a720094194866d04f200d45a7805700b23b34469833905ea3d02469c90b1d9a17242e586610a720094194866d006a2d3c01784ab062a0c640a9840711a622ec4a489390bca2e2a485c025065209e402b80590956361c19b890b05ea3ce2485c3290c163b2c4858df29b230a1c10a8d8b8e761cc63dd873092170ca43368035169e37bc48583290cda00cc2ef8d8b1716363c0cf88129b1700cc6c588229b0f009413c805700b2364417a8f4900ae09e402c82f5006a2d3c6c3886b05be379a6c3cecd00ae09e402c82f5040600941948035169e12ac7748f391b0e1a5c32b831902a6234a6c3c58b1b0d3ba602b827900b20bd47744f49867a0ca43368035169e37bc7a0cf411217252448588109e83361c7744def8c16162c2b882231ae5361e33685df06522e2c01988131b0e37ba79cc03100663c266c78cb10506377a774c03310fa208c6c3c2df033e361a6c8c203004a0ca4336860b006a2d3c2558ecb04da0ce418a831902a6234c4a488110bce2e2c49c858b1dd134e601780351e1134d60c18d3891a7177c194866d006600d44698b8b1b26325c0cf858b1025234e0178033006a208c0cf8d35181236440c183ef126a234c784c46708113bb60c18b889da70c6c1958ea30fe53b26018803316ce2e3c1418ba89d4b0cbc751c0310066397e33c8e569c3b21ac3348dee979b00c4019884f0cf22f326f7c86b10da177c5c54d9f8b162f6a6cbc5e71715242e2f38b8b127123d602b805500b2016c27f8501121623d447081431d49362e0cf8d8e9b0b182422e86369ae7162c30286329a6f0cec6504ca38d6a3a8c7844c979c221504702476b8f761daa628c183069d30ce00480070299302e018802f0012001c0a6816297fb3bb43a44be18fb61b741a64b8b8d423b4c35a4b79896619923e1c417000e0034764448f8cde178c29886a71e66096c3a4874d0fbe1f2c3ca87c30a86193c24a848f16d51bbe0cf8b8a804b00d45a789430c1600942c5895309562de4377881d0bc615dc29886711716151443b87951d961f7c4b587dd1da12de640e8035169e250c0cf86ef909600942c589530cf21bbc43b8689006a2d3c4a1881d0bc615dc5f0889f0d4e096c79987490e9a1f7c3e587950f8619bc5bc4bf184ee19925f2c6790ddd2f860188033179b099c19782b09717178c2988671064e095c16f8545050e1e6e3cd87bb0e752de629885430922193a5b7c25705be0ae24a3c5c70c6d1be672f864e8a5b13f429646ef806200cc13282eb055d00960128033172a009401a8b4f12862f4c2a08bea8afb3d740244025806a2d3c4a1803309562e2c32b867910962f3443b80251ae6182c318881d064e15f4465836d1b16054c19b820306720c62372c22104520c622bec05700aa119c0c542e580923d74049419d8c12117431840258dca06740128bcd10ee2e2c33c884b0cce00d45a789430a6212ac30586330c62090c40e85e3064e07fc10a872f0f961e642a5836d1196119c4a38ecb12d506765f28953171619e44258035169e250c01880330afa06746518d97093a367c34882e51b0900960128035169e250c37286f906da232c37784ab0fe2182c11486310d9e119c5f046ef8dde00bc0198bf1016631423f8c60b0c651be60178033006a34dc0598c0a8ddf00bc0198b788dcb2e2c33c884b006a2d3c5fe8942804b1be401a8b4f12862e2c5f28c9712a619e442587f1004a00cc3728d730c1618cc3188b6f01e6012437187cf0dde30cc6cac36d1b3130ce0178025000e012c01988cb011e115477f8bf096df00c4025800d0066016c6198b6f083a0e6a6b9c84b17fb067c40e46e58df200d45a7894317162f9464b89530cf2212c3f8802f004a012c006803300b6182c318881d033e1b9404f840b0736))) (q (q (ReplayFast.packedGroup 6 0x1bae3be86ea9f3718341dc83c70add28ce5198a409ee306242974a339ee228cc35b4f9986060d026b0cd671ac2103462f4f97893a330a7cac6950cf20bd21c6c38d1a6d1d563aa80489f2735ac6b084a919c515562ca855486eb17cc1ba8e549f231a8c12c86c11f1f1f043f04a338bea13bc5194f8d8cea39d41e386989f1704b40854f898cea3c7a7c3c1f50b393e162688d6a9f070cbc18b4f1583e20bd23d4c3d109061e8c3d48ec71e2a1df4273841302ea12ba392c6e30e4a06ea7c0c20306293dfe3a98f6c9bdb37b46eb4cdb8bc2336a7bec1050e0e1b5a7bdc67b0be21ada7bcc3330d753dde03f8efe9eeb01fc0534f738cea3dc62788a568f3b185436647758eea1e727b7c5f50d713d462388f1f8bea1ada78dc6770b2e1a5a77dc6130a021b32765cd2d02de341a747c1eb036d39d633a86969cc307cc2ce4e51803e042a71bc0e5021534de26584c50916042a66dc36d0a8532360f581ae9867184c366442d8b8a10b2432c35907391f7e2bb86968d8f19c436347d587be30ca227c03d089d0b9601382e48f9f1a9c78d47cd801e336a3e5c46d1ea11f263ee8f1e8b47168c73045558a6e15523e3c6871df51f163538e508f7f1aac69b47bb8d563b2a372c6ad0dc91ee60f88864856704b415947b18d4638da3d5c15119191e862588e8e8f3307b473a47978192094a17ec6a705f9150e298854281eb00a407a41a5805606920d1c02b0345068601581a086df00b41b74091804e0242046c0270119023e013808e8127009c04941058072041204fc037013d06ee01d81ba834f00ac0d341bd807606f21c4c03d07110e2e01e838a870f00f41c346c58d461b122b3c5330acd1cb63ea872c8f271f543cb46e98fbe1ba20c7c7df031d1e3e3ef87a08e1f1f7c38747218f621c82379c7b10de51d7e3d887aa800b1f24002475d8f921d7a393c7c90e4d1c2e3e4870a8e071f24381473d8eba1cf2399c75d0e651c5e3ae87168efb1e4c3be47758f261dd238ac7930e2916d63dd85b48ee71eec3dc47398f961ce23b0c7cb0f311d563aa87608ecb1d543b947358eaa1d92394c78f0e691c963c787288e471e3c39146d58f9e1b52369c7cd0da51c663e687248c9f1f1c32746eb8f8a193a374c7bf0c9d063e38c818e80931bac02446e38dd20122370c6e300911b5e3708048800b1b5c00246d58daa00123a9c7530eba1fa43604f6d82860bec32686a305fa16cc32485ad0d821e163f087d50f0a139a76fc6a31dbd0be635382f886031a9c18042fb8d4e0bea17fc6a705fd139e35284e68a8b14c42a245498a6215222a3c5310a8d152e298854a9e9701147a54415808a10527a1c03f1e853aa60208ea899431aac6504eff807e3bfa5edc53917b5242e22a890a8f8717bc3e14d398bde34e2255c6a909553bc63558ef09d43010c7504e9f80623a7a76dc0411db53aee3548eba9ed7180c75e4e978d5a3a5a745c1e31d153a060f48e808397010c0e5439d808a0e721cdc04507350e660228398873f01141cf46d18d561b42367c6ab0d9d1b3635586cc836300cc0d843198d5a0c620ccc53d03310d9629d83648aeb14e42ba410d80820432087c041021d044e02081128223010408840a7807e029a04cc02f013103ee01880fa8217010408545578a6e155a2acc5370ab115ce29c85728ae314e42b8456f8a7215ba0d7c033035d06de01981b6836700cc0d941b5806606d21bcc03506f10dde01a837686fb00d41be437b806a0dea1bfc03506fd0c563568314862f1ab418b432d8d420cb22adc5370ab51af635486bc8d731aa435c46b78d521ada7a9c03f1ea53d063508f409dd31a8477448078066201a5a7c5eb169d38fe01a8e3e981f083c1058c0e8da71b4c0024f698fc61de63e587791d4d3d9e28f84e4889f0e942274f6582e23192041c0830ba53d8e63f81711a5d3d761ce853b06c219927adc5cb0412081c3328f578912122c0114e358b9617240448ebe9b07353c6ef83491b8935c60b6816700f202623b6c2df0dde067c6c185631ae11b26351860308221b2471a876c9ea7031420c8f42882b10547a5c35f07353d2632986949e87020c0534d9f8a7207246cf4f418d4a1a9c5444f3f8cee164c34a4f398626174a785c5e3033e0852774c6a50d462c8a769c6090a72162c7854ca399463a4e02284ca9c3b14c42998b349bdb37b41a48d6c91a70bbc4694def85de041c16b45558cee394c2aa4d87820e23d269ac4c71a1f195434c4cdb80360f847a94ca38996131c1b0839a98670d7c619850e992f14bc437c4e110dd3166097812d0d3130ce26f84c897fb195c5e6c6950d2e04ec17a490b8c120f6421848f589be132a469c2ed00d120a62cd82ed0d2d201e028801303651f76020804305b51f4e62c8cdb02ea343a3e1c60908aa18da3a4c6a119451b7e36f87488e83195425a86988d8f14c43ca87370a8a0a1c2bb82dd0d2d1b0e33485df0d6b1a8435a456d8a72367a012c8d30c1600943508035169e12ac36387830e821f0c448883d102207f45f2886b0d0a3aac3a9875d0fd23b4436189390c0614e42c585711ae62384318856f043a10542b647c3804a1d0436387830d4200d45a785df0cd21ad43e887df0f862f943ee87830d42177c33486b50fa21f7c3a48033006a2e2c6c987d30b16325a3eec7830d421ad43e887df0e92) (ReplayFast.packedGroup 6 0x43b629c853b096e0e72875cbe317be14645c450e98af22faa873c3bd06f524be1de80cb07f211ea496c5370a72014c028859c925714dc29c892d125615e449750e5819611ca871c5990c613d1e32983c51e8d43860f681b2a1bb2e245d78349174941fe0fa82f49fef14dc29c8e9d80ca018c2ce4e3f8fb21f443b98e591fee18725cfc0d108f12d867998b9f06a10b3e01c82cf188520fe2db85bf04790b3e16786790076318c5b082c918d20b3c01e8c731d3e30d474e8c791c7e19dc3468c711d3220fc63f4e9d9d3e30d424e8c71059e00f471f8c729d030d641bd4b61807a31cc5b084c318f92d865b08c7902260b3c06e8c35007a31cc71f849d18e12d8601e8c730076318c7408c7f059e04bc08780dd0cf238fc3488677186a31c46348e99107f31841418541107d0b3e01d8c63007a31cc5b08b5f1d3a04bc25d83b920fe010416782c90d2e15ac7ae4e9da1ba317c0958b6116be3a7486fd07d02153a7686e8c5f025600ec631803d18e62d845af82d1059e0b2474e84c10219437601d8c6321ba0b4463750dd807a31cc5af90dd16c241f408984c18982199286ec03b18c6437c01e8c73059e065c86e81caa1bf07940f38c65069231a286ec56b0d293a7e0948e9ea1b706440d750d984e6081c18a4d8d8ab607bc72a4c21984236341068dc0a1af03240688402a1ab18b431385d2a1a7120c27350d1803a06ca867c6050b1618c2866c5770ddd432e2f683311ff54326273878b0fce3daa863cfa10d8118ee0cf873c8c7318ec2db8638a18b17bc23386308f8f14cc3e350c38256043275ac3811d6943067d58eb91d8142fe1248ba4a17b0e5c2624f979c363e5c71650bb8286334a85cc5790bf23b0285bc6c10b5a0be285ac249042942ce13683149d831774760473da062095c39e4e5386fe0f0472950b183de06da857c5fb207542b61c28f6b0fca1dac20750ab8286040c66950a98c8618f432086671e563c5c15d84ad214f0b742678698a14b1aac851c2650cc94286124834ca13f07f417c509d8f261ed284dc1392133033c0c5509784d603dc15650958be60ffc2038e550196165c2ca8068a12715e42a150919d6e1b02847c13509c94236841812f021a3aa425a82cd2101422684484e909ee26f2845c59b004a01a2844c9b509e22712843c47108f6031421a508588f2162c1cf508381ce03a4840c68d0cc941fe087907d81d2039c332507b8c2208e2824c12f209141e62ba859c881310242de8400a0ef09cc1038316a0eb02ec3b8844d081601da743c37b06ee17cc7435073804e02dc36b50718b7e1744202506f878a11ec836c6290c4a174a394c2a101f510ce33f855a885b10b4219424d8dc61ca41264f95878a0f0c03380651f2941ae0c18d6aa0d3034423d5067819611e2832c06700c61392831c13903154186378808ea0bf0eec1cf505d8b6e1714202505b9cb21d5c1a750598c3638ba82bc06700be11e282ac5d90cda0ca435a50538c2207242b8505187e60fec2e9504f83b200ac01c81190dcd40a605f90288e171c2c082504d81d61992825c1950365412625d810ca08f19dc2ab504585861992391c7230de9410e2a9837aa08301b404f407780ee02fc0534f079c723964783503f8eb21d5c7248e391e0d40f633082d6a0771a9c32285b50e9e1f9478346458c8a192c81cc6c1206f392c17c503583d606ca819c1ed036140c612b82df050d40be0668e709deb00d477a502d93ce0c7c4bc502b864e0c744c7502980ee0262813c4f709e22c22812c48d0cc92e065c08542a047192417c4c9f805200b40158c9ea0430b1c088501f8bce19ac35a4865876a21920d0c18d034125be1958321065225ba80ec035005e100a801c6ad2005403e136900ea037072c11d4fe79fce0aea80cc12b0221401e3078709838e15d2380c0f50e021c2262bc17518ad401616e834e9fd7080c7f54fef83b61b9a19dc26d0676401480345e18bc23fba80bc259063a0bea807c339201d4056081868b2019404e33a8694a0230394086500f84060c62806c2df04ae0aea805c2eb1ff9402608182ba94eb29d421c8a68a00f0cec36750058b8e0c62801c26d0cc93fd633c8ff49fff1e343c58f0f0fce3ffa2a2c19f0ce21512800c5b306013ffe77186c50b5a19241804ffd84ca3a227fdc67d0d711eee30a87ba9ff319d434c4ff78b4e0bfa7fac2eb0d313fce13282eb05553fc60cf82869fdf0db42a54fed865e099c7db4feb865e3a5a7f4c38109913f9e16e86989fcb0c2c3324fd984b63f627f1cf5b062d3ed63078fb49fc301dc0114fdf8c06399a7d8c6771f613f760818385095d3f6e094810a9fb31e343c58f0f0fce1f142d68e669faf14cc3448bc09dfb096c77e46eb8dd612b276bc1030d1611fc76b4fd582061a2c2688ef29fa7040c3458ef29fa3096c17d4fcf825e044239ec73d0c9d3f361ec85069f9718543674fc98b66139a7e3c05d08f53f1613382ac9f8704ac0854fc18be60dea7dfc31f03fa0bf27dec6170ba53eee18383409f73099c3324fb784060c5a7dac39708553ece1cb8f9c9f63162434a4faf86ba0dda7d6c60d0d993eae2f3832b0d693ea63f386c49f4f19cc5e04fa58aee1a527d1c5891f393e8675686b49f3f1f4471c8ee29f3b18442b74f9b818a08f27b9c359073129062c78f9b0d2928ce5208f731465)) (q (ReplayFast.packedGroup 6 0x150a905c5330c0216d2904c16f069d481e1388022a40b0dec204520383920b5a900c5f51ff547fe30b842a846f079c11b51fd8d0e2f028fdc60d0ae147e606f80faa3ef1a9c3c3878d17823c3c2d88300a3eb0efc1bb51f382861f3a3d4c3850f521f1a5b0c24916c147c61248350a0b7416c7e851ef88120ed420051bda37a05328f5c14d01be05b22abc3e70c4510ce21991eb0aad47b6231837aa3d70f041bb51e987b210128f3c01f02994796826814ca3c707145ed51e1819202628efc5e90b694776072915886b70d6c1f151db82de33aa723c48107a2139a33fc67f1c8d32d62508cb487fb0fd41fe85d2a3b31ba43ca51d7a2b2042c07c82aca3ab16dc2e283fea3a70efc1bd51d18b1215c28e7c16d019235c2723c5f31caa391c2ab5161867245826e4c0490eca1132653cca7093637228e6c13501f50e5602283950045472e0f591b8a39315e45a151c78bae15e485c909d0a89471611c82370c2e3dd28e1c12f021941ee0e4907aa3830344129436386c6123277fc2391dfe090274ace95237f3aa426642178bba085a8dec01b091946ee35284810f8146e606182529c8f06ac7234d8d8ab636340d751b79b26084461251b5825a04328d9c2031d2d46c60b88c6aa35f13fc3ce51ad8d0a38e472c86c10b5a3aaa8d5c201038606628d4c5ad0d8139ae2348e6aa34f469c35a51a5863a175c8d286df8dbe427a391c5fb064e092439151a79e0a3aaa8d2c19f03fa42d28d1c3210d6a1f4472c86851d5616b486351958fa216b48ca51a182863b8c36285ad0b56191c3e7519987760e62756cead0f61460639987da9e9f11b47a7509f84b20c8c84f508b8b32422a84ac67721293f8e3568fe28fab0d8c3ea4e418d4639028abc5cd23313e862ec8fa0a2430ed48ab4091839e0242152c133054942161db90849eb71ab47ad4f5d808a3d723a9c6850ea53d5618f8f54a15b1ab489046458c0642b22d4c5a90c8945f60199180a1ff0ef48be4f4580823d1206cc11f01b114d60e790fe831f14d40c7518f8192463a0d9c1ef036545e61e291789ff70cd47fd51258252449288ac51d222906860e781a08e5304cc39447c78c021f1a820c0ab2081467e0f581b0a04304b481047a186ba1e828cec1f10f2d0b3e01b82ce9d030ed4740519b877e43c27b9c3b51ee510561db8414895716ec2554e8b80663a2a3a9c7531d5539062998e411da146668268087029945ce1359172a32f3b1478e8149062d3e867d08e66a32b396417c50398b3e169c81c5193829e05540694f2983e23ca28c8c379003602628c7c1eb04a50ae63e0873f0571452e1bb914b06f5463630b8076a31700e408d85648007000c04f5189818a10847ba51878b7a10c28c2c4db0995460e30b842e8367154c0d951819d16436c33f8374a2ff08c42e9517d806a032c1fc8069002a0de28bdc139019e3bd28bcc3f70a9a0dfa8a9c0cb22a539960f98e64a2ef021c04285d2a2eb033c23d517384d2008a8b8c021036145be21080c508e545b630483d922d717bc2e94f4582563d127dcc6ad1f7145a60a581491d7d242e2f783d90436242a75cceb90c451d062658741098908fe1db839a846f08fc2e38236a2cf28e42808a48a2cb1f847248fd08e2f393438b87e91ccd3f067e084048803100420285f31d01458e3d3854aa2c309b47c050938bae424a8afc0c11ee945763d88e4d0e2a1f9a705c65705a932de7058cb6a2b7130c0865159825a0b1c08551579ee60d6474351559e6e44d28a9c3f901314136076904ca2a30fb48a6c06d2299453e031805f03154536055808ea29717cc2ab5149877201a28a3c69101c54516290818a8f031b9c3c084d6a28303148a04f67877204e425b8f66a2870f941bb457d80de02dc2be9138a28310740534423878e04e42114ea19d4215ba89fc3c106f5154633c8550a27b0d641da8376a2770efc2725139816e0fac0475137816e0fb4047513580de023a899c3a5070d44c60fa8068a25f04e4060818aa25b079c17a512b8b2617ac3195129a0fa0432166c2cd0cc9449e1dc8398a24b03740865123857e1992890c67904ce3a4288fc009002201a2151c007001e01a2149c2a30526199288ec05d00be0afc14882f4a23741f4888511986b60de2152c0fb052a0a94332407b80f601f42e951178972404288ac3c3025e12e427250438782410a86dc1e321b5444e02f80670132006c1bb5011825e4042211c02f018e01a220cc4190846174a7aac1fd1e0d3c9e2818c328e471a1416f8f2d0d8108b6116872297db2fb45914e998bd60672391cf5509ee3c9a116c4f11ea9086e110822d0ba5024604887230341036606c828301e9084e10985a7043515462a88e98a22304bc25c810ca21f12fc074810ca21b03947544e5d80c23972885c1cf031a068a884c4271ee9441e23c84730bde101a882c3b5084e3dca732c0d11cc92e3617590e096cb0104021903c96c72d8c5c68ba9050a2d92881c3eb016e024a880c281023e03d287fc285034140d6037808c96cf14dc29e903496c743fc5b3827f16c543fe1408283171d2f560c68bd4a1fb0a848704b57807600dc5ab50ed877243b287dc62f1f0d438629b853d21c143e672c8736a1ef197c29c853b0992131c20d839aa1eb2f4c24e8be2a1e7108403b50f18a6e14ec1bd50ef8a6e14e47c38e6121b9) (ReplayFast.packedGroup 6 0x10dc9719306a663014c02784e49df31824022803f07b23be2997c5890ae54cb6306921c911b223427884ef11463e2444144178c1216f420b8630a6570ee41e1842aa653162c2b75327803e0e62992c68516dd4c8e1ea84e6a64312a4683531f868e37ca7edc0dd1fb54526022914887131f84724909e800701242b287350dfa000c1c447518d061d428d4c17118d90c06241875120020c043f091a8a60b4c143f2531d876e0e7298dc6430d69469e33591a6a63311fc34185b09f4f12047d35037812a101a3a4c1fd064a1d2498c8643206d4c66360863d0e914c5e2ec86b4a62b17b47fd531383de06c2988c5ed0d714c3e1ed92faa54b33d40b98c6aa53738e47728483254a3af28cac1fd063e0be2320c64d0c8e19041909039a0724a6c8ca86b4a61b19e40198031055d395e33c909701ee40cc72b52c187b24b02678cc6919e205cc6a54bd580762f523d7c6070f5d4c2e2e883fea613086405a8214a60f38a42918d6ca60b1e9c66d5303827a3fb2980c1b90f913b0e2fd8ec28b5b38e42d650239da2299a803d2a1072e3ed480381091da916b677186c50b5a408a94bc4670a5d46fe3459296830b02cc0c286f48e03035c08a87009d5719548df84c48df31a8c12d86f91d551bae353825b02061a2c37547a98d0e1ea297fc13d09cd4bf60688474a57315e495c50b78d0a42da2b4c03d007615a297dc5ef075d4be609e8e46a5ef168c51952f58906050c27352db8cee4b6a979c5930c714b6e3038f12952f17b496c4a8588e2359a533d2db152e2a142778f8914cd4bc62c98630a5df0ee41ce52ed8c8e1b12789c5eb0b2644ac79f85550c623c4c34b52eb819a094a974c01702194b9e03f814ca5cb10346815131878a44c2971cc7d02e6341a970c2570ce61f0296fc5fb1dc54b761e28f86a5b713c45424bd5839e2f5296cc6750d6d4b5e34884b50cc94b566ea8ca9093a373a31dc3270c754b4e1ec92d188aa0ffa967c4550c121eba7dec2031f794b162f792c4a443488479952718906168a1d7c6ad24e10dbe1d7836ea03b34e480e45e18cde17822b4c6810ad1336e3378cda8a8b178c2a252cd80761c92965c5ef0c654b2627884fb15694b1e2338405081241741ed913f21894b162338636a58713fc36852c188aa10aa95fc43708091b463668e830da119f619a867c95ef120423f8af6a48f17c49234cbb892e32ea95ec05d08e54aee2fe843f0c394ae62fc861ca46b13f491a52b789fe3bc295ac35906f140067248ec720014ace6f585171a954ac6304842ea55f17ec30e52ad89da13e44cb42bd807600e415e5001a002139a955c5c5080d19f633e86ba954710fc2228aa2a553040c57a52a7a05247841f08430a34313f4292478b9eda392c8d047519e1e1fa43a8878b09061b04952c5ab09cd4a8e2e8823aa3bf477c3a752a1872e133285bc25b216d4a7e3088570a53b037c8e6458d8b1a18141c8856e9d8b02541ee84048b9f173c11e43738be63b141b98022821f04a4087437386e60ffa94dd039218d4946008929a9f4317ec7d0501d8bde00d4017925120394a6e02780fa87270e4c1b2529983fa1d4a782c1fd064a4a1c78282f8a3bf1a9c0fe83cb23bd4a5e12d86a70902050c94a84e70f8b16cc2d786f90f894a5612d814323ed11de23b8ebca52717ec75e5291833e15143cd828ca1f309640fe819f05fe43e4146528f8bba176c4cc528d9cb21e5292ed25d0d9d070e0e182d2a517070c77f52898c061b022b4c5ff0ad14a1e192901ea50b059c0b6928380f20532940c0c1014d481e1379206a4ff3d54395527d8bda1ada3d6c60324d90a5e14b86648c97392432587aca4f711fc9075279806600c41584e418bfe390293bc4ef157d468e23b8e468b631a8c2d850b7a072468a758c5dd1d61193e1c08e328b6316a43278bc11e1e1f8c85b45a98b6216a293ac32f22c149ce9398a0b064e2712939c329065625da938c60b1dd549be6fe8df7093a32c2936c5e70656431a935c3c121e149a632a84cca4cf242c3e152658642498e18f89c4a4c31aac30a8eeaa4bf17d492d525d8c26141c368525b86661af292cc1fd23e5495e7bd837aa4ab0c342e9510788fe168a80ec05b006a00bc02a91072039494e133832f1f01494622a83d9080547ce1e891f2a49f0ef41bf524da09a45dc0a6524b866645827c0c33d1f0149261df837ea48f00d4019855aa48b060c1a944338a6e10ca921c33d236510ce7dc826709123f8c219814b03563d5a920c3cb241548fe72c909ea47b14cc30083d10b6948ee084848b01dd48e627d923789e22ae28f6cfab1e0a427a731c40523da101a2d1c3210d42096c34585a31cc61ad291ac4530a4d48ce33c82671eb63e0a918c47f23f9192e2d8864b05f11bd617486f5011d1b4e36986eca45b0ecc916522f8cf20bac34d436f8a820dba916c0b72142023a915c6771b193e0e1338f82a4530ecc2b250098d164022913c3b308991bd63a386f4a44b0b7c3c849d1939615e44e85223865626fa910cf051f55487e2bb9052a43b010c0228574a43704f480750a18ede11323c8cfab0f2242823aec7710eba0dba850c32b214148663a8878b242f050c72352158286405a909c1fd1c7947f629991fca35709bc8d55211803e00845f84dc38af2370a907c6a704b63ccc34586f89fe719e47f9520d8bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x123e5ba82b71731100e201848f0ca6466c34a493580ca019c17a437d87ca0df2481c90317d524b614e90e0891f100c2dc848f0b8218cc143863101a207c40788f950a6e3d2409d850d1e49240e5ce856317b1123e29e85372066123a32cc1f1238114365f58bd30a822e52247c48f0a1a100c29b8beb17a62e542a08f49165204ec5f0450d891e14e4078853d03e2072c20186610cb214dc3298f4909c2136c7ae8beb17a62e545ce8bd90ac6150459b448f880614dc5f58bd3172a2e942a08b3b0492272a201c0f10a6e14e40fa86930a1a123c4968ff71f0e4d3c77a83c505ea240c15084030cc2194c739852e880717242dc840304a62f7c5e98b4d26a60fac4d04903891e24b49a781f51fee3bd457f469f96762a6c50d46898b96198481e448f8d26123c5b286890b82172432f8539008200fc0228959085e13244778f0112051a2634486930a6e14ec89f869e8d13123c2cc81f504a23a32247c5370b3214342e081f50b7218dc23785cb1e9a3a34349857701e214e449a8f4f05ea422c792887d12ae208c8658689091e229249ac5990a1a170496281f50b7218dc23785cb1e9a3a3429c80f10a7a072c11c823b1b0a0bcc09b89350682172c3308f75062d24d62e585c1047640a42e085cb0472274419b830702c9143629c80f10a7a07d40e585770a6e143449a89371652292c5c68783266e0bcc50686ef138d1e0e2e085cb0b7209443c1823a971b14349a781f51662271c12990be96cb14dc29c8b648a1b1a4c29c80f10a7a07d40e585c10b9614dc28682390482030c73890eb16cb0f1487d450d8b96170429c80f10a7a07d40e58b8d16ca18bc11d80c50b321a4c5d190f717ce10842864ba3825a447c8ac4b65971a1a4c875902f16c92e36349853901e214dc7c3934f1f2a39c48754b7b8a8a2dc6946909e81e327440784b2d8b8216e431a8ba30a6e14f402f80cb03622cb25b2c5c10b7218da57fc6930d3d20a65a38bb507d62eea34fd0f516d903c634f80f1171a0bac414833715fe275a414c33710520cac5e24b538d2614ba078c66106721f740784783818a18da34fc7830d3e437257bcb7116a605cc5bd469f8f061a7c5c48bc5068a2eba34fd0e916ca1984329869f066e4c34157815701ee058457b8e348d3f2d94078c0f10b92403c8b4901d0d3e25aa3c1d0e90f062d5c0a9900e96af1984329833702ba0aba3c1d3490f06088c87485cb0cc2194c15590b310522bfe4b78bc4905314dc4eb8aff14391e0e32990e90cc203c49a482d310522d9481b812b1e32093c9ab82ab019a0ad457b91610f0601a47a78b5712de2e3e4eb831f15392d5e1d08b57177e2e3c5d48b9916b22eec1e3802b03b206340dd80b1177a1c6409386d6a6af1984329815d055e4d5619c8336a6932d949a480f08f0725ac42787831d914d26329934926a304e434c53498b8216e431b86331697033c8454aff953a2bfc5a550e9a1d203c42e085b926920a1c31a50e9a69643a48e4c523213543a607886530d2e18bc86e48298ca615dc414869683ef06fc0fb4eed8b9216e41ff822c97c33c6477648298aee16e407885c1105218ca5dcc66921d120a612182dd105203c42dc82eb17c200945dc4be18a6e21444a5832917c21b0a5dcc0f10aee2ee2874cfab0d860ca44bd503da2d20c5a5dcc5c10b7218c47a380d111a520a62bb80f10b8216e4329896d12d618c431988290d2e3d1c0688bb8a06f198416a822320792e4e18c8336967b472459e4b4b86462e3a596cb93041a2d2a57fcb3d033e275a2b3c6870acd2ba62e485b9206d0f061e3907881e303c49a885370a723e1c1e0869317c6125c5e949d18b72194c35b40f1a6a203c432989d10d2a4d545f549d185da17042e486610cb214dc29c86531292252c59b8f4909c2136c4378f5d15fe2f641c28ae908be028c21740f1a6a214dc29c89d11fee3e1c349934f078a03c40c590ea81e34d4429c853705d603c45948b2d141a471c4e349d181e214dc29c89d1165243a459649d1a6a203c45f582ed13a209245d28253019a3bb29aacb8d172a15048cd8bd2a6a3194c9a68ff723fa4d3c34c83c726a2062c8775353972a2e941068b4ca6a3194c34c90dd0a3e2f9a9a7c5370a724d1e030805f0b394a462fc90c0a3fb14e429b934d03e639845a0c06104a5274629b853913a12c0e30d8ba495ef1984114822505a50a1e29b853d233d03c6078934704f203c487082869537067c4ea42878a6e2cec4ea819f172903c60788a9b0cc24d345d5833905a503c629b8b3b0a722d0432986a7050e03c43388259269a3fdc34c83c70b3a43bc02f818b2522136c80b8b0315ee47f43a640f1850e03c49a6c6530d2d03c650d80f1050e19843299349055e4d341e3815d21dd4d36143934b8ca61a629a4c5370a7a4c4a078c28701e2194c1438696a68f0bac50d428785ba4d1c29b8b3b05d6286c338825913aa067c143923fa47e1cda9a3c31f13a94a460a18b20975714dc29c865303d21a645d0c3c70b3903c62bb8537167614f44ea93130bc63fcc50d867116c6096419180f125212e0e5d58ba106922e0a9a2c3c308f14d0e26d9012a68316fc2e386329e5f0f0c797533f9b42375c1068c30a67b374c6ce820d185d4cee3488e90a30f16dc8c353398a2e145471353378b32166c03453359c5238842068c7ca667) (ReplayFast.packedGroup 6 0x1c3ec87d70fa21e9c39c8e390a8a40c42bb8962905b015401980590c3225aa413c82710963e2441684ef106d209e392866f000e3eac3e88e39107a211442087b1104d21060038d9f1da2210241ec66f1f561f4471c87d90ee6001c2fd90b921823b64420857720a6209a392c007006600d4392883d0cf62d3c33b8559109621142bb87f30cd617ec860472590d620443398007006600d433d8b4f0cee15642ad85890baa204c40e87250d0224c2435c007006600d443588f10f6638e4482867b0cee15642c48be712a61c8c3408c5710ed241647887b51c92427c43589430cea3de444848f190d6231c4a192d9117717542f685f51176001c02a802f006a0164129893d0bf609243118dcf07d6306a463c007006600d433d86770ab22f9c2bb8cd890d700cc01a832d0fb21dcc478886b0cee156c2f988c690d723c419687d11c721f643b98007127a1c8c66c886b0aee2412463c6af000e00cc01a85f70cee156427d857719b2231a478c32d0fa238e40038035169e2fc44358d9f11e133662fd8ec098af001c76886c112a617ec6cf895c9817414c71981c90d26412416b4bf18656001c2f3832d0cda1f5c5c58f2b12724c940dc856c97cf00d44a18b4f12b92f862fd8ec11d6e3b625b0c58b0d29258e43890531da22532154c3350551252611182d692630ca4863492980723df2492d00f04da3b840e487c8920b414c478ced11271223e5b0840690fb083c6bd486782ea338241ccc5f19c605d468a48239a620a146a1400b9a1a315c66c4007904600240038ecd029a015c02a800b0a22219a005cecd0f761aac004800d10722414431888b235e1234478800b08fe247433585a2907300240038ecd029a015c02a803309e221f40c5888f1262302c0a1867b066a345c494880f033e20e243ec009000e3b340a680570f76042c355800d235e12340058877113e42ac47f400b8012002c33a89d10cfa2fc23c3d0a90f0d213e14886b89047249443e88230cf625244278055006601640cf8a9712c625ae12982491af924964b584f112492d861ec8478914b0c7c5b0487d90fa19f44b5487d97ca21f4335882324423a944524bd986623a8a5ebc66b24e12f4e448867b113d2f3e435867b10ed2efe1cd84cc9773414c0e4869305b12ed61b68e448cf719ec9234bb3808600fc2e885c504812ebe8a6840d21412eae0628baa877707a41dd856b0b390ed61da92b497570edc20e8474975302640b24b9d89e227b25b5cb37173a12845b549cd805e14f429d89cc9733197c5cc84c8971b04e45c64ba38b9216e42034b9d892e2cda5ccc3b721ed2e36054818a970f0f0c8474b8395fe3d225bfc68504b60c0257fc3c515fd2dde5f38b77222e2dfa5bac3a50dcd2dce1d486e696cb45543704b5788d64d3a5aac1f51de92d462e085cb0a7214f40f381cb1d0a0b140688f9a932301044c84b4b8f162c3259dc1f51d192cde5e9919b17a649ac7a44b2d8a3e418a581c12b03152bfe29b85390c5e39824b9c9df13f20c944b94a9b97d62c0c5ef4a5997ba10345eb4a55956e050c5354a2b808201142644a17933e4ab44cc49e9a04e2cac2748b1a939b00fc7f0499181ba3afa4c2c5c90b724b424bdc0dd2221256629c853b2639255e036808c91030fb4049487f8a3a139243dc0b70dc10006000808c834308440d041bb83a60adc0dd475b8eb63b42392c5fb0bfe27322a1c65317561a5a201ca9b02de05c45a840f1807e010c12040258b72194c35b80f10a6e00945298a5b0e4a150c4f485770cd2100c86e853914aa2204329869902720ab452c929113091c96078802510fa22042dc865306361ae44bd8a5a8a870094078854313a2296a2a1c4030ca61a5c4ac862f0aee03c429b802514a619a42ef828712ae090c43d887f08062ebc5ca8b9d0d862f7c0ec818d0fb21f6c3d386dd0a860d441d5812301761c924bdc3210d1228aa156c5c10b722d2c31b4025855a274401289590ca6100c34b862f0a6e14ec89f8eec804b27441568959080614dc29d86530d2e18bc89f80250f0717242dc83fe804b100c32986990d2e07cc2dc802501e2255c3c1886f12da13ec46b4959880647f24abc5390a7a07940e5474b82723c62156c0f1166e25641a082ad166e100c4c8874b0b8214dc2dc85390ca6255c197897b142e284c3349291143618dc86e85230d31255e1568991166e1d2c2018aff01e214dc29c832f12f6285c5098bb90fb21dcc85c8a1b165a255c9a590dd0f06418a596c653170e1a6c5969062966f15dc4f44aff865e060c5064a9b96e605d45aa474b93a2264450e85cb0b820ab40788539065e2a6c737874a95370ab44e88991143a0cbc20180f116ae0d045c149e988064d324c8c40305be2eba4acc5c10b9608e45e789578a7214f4247c1e903950ab61568bb308062ea4247895912ae3b24344495781e2100c4ab8ba9091e213c34449578cc22ea429c865312ad25660788340891f0104021848e855b100c29b82ad12b20044027880710a203ec5b14959855a2564427897b063e1a244f44959864e0c74411868913210ab632984030cc20aac29b853d055a01440d842ad8cc2172c156831701e214e43298403055639bc2e082870e950ab62018661261a194c15680df1d7e03c429c82ab1cde01fc07885c10b9645a41a0824092af0aac1568e6f1fb6)) (q (ReplayFast.packedGroup 6 0x1c75f4bf1800e3a125f7c0071cfd2f9e0038e6c8047001c0114069800e01a25f2c7a9132d2f66490890111da1ea44aa4bd5984608346c74087810e0f8a3d2c7a51ed52f4e26d8524979f3e7c98b4bb1800e0f0c7884b7587f2444a465c03d11952d963528fa686031a0c1804a718cc63a524c2c02b17a925ae00e8e56905b466c41649638d5a3ef23d4c6010f5123fe19188fe92bb19e473b48df822a237a3f9c3e10fe5249619c8924890b121499149538a764c3a1c9c489072509c6138923a929b19e47e249498cf23ee24a1c679212d24f633c90a4855719e415549398072341a49bc6510ca61954152491d8cf2475a48bc5ef258d24468788e86920b19e473948ff8ce243e2478c5dd216923ae2e4915691c3001c1e381f31735237e06b80f491b70b247c548cb81762dd2463c683207122ee16d82d301d246d244fc33122c121ae45d889f10d6232c458803f008a222c463925b11b5231e008800f029a22c446388db89f22482465c4e91175231e027804d00223fec0c580fb10ee059245dc89f120e13bc45b489f90d62266022803f112b0f648c1489189d213dc490488b8b6e16f42174877809a003c04c486d84a63d3221ec5f11ff502761e5843d013a1042435c03f0082142c42f886d120e237c438886b1dbe1f847638877188205bc7234877808a01040b98cfd081a3402438c04f009a062a436c04f009a062c27488dd030621ae022803f1ac631742068d5e90c7144c6b1485f926e13a4493485b966e0d9c4c24857800e182c86d8e8b0cf23c4a214c429084a174a157c679055d214e25c8fce909f03047384473825a443c82290de81033d4c053847908e60204305916a9097001c8984845804e2d92420c1ed054243443944837826a03ec33c8729077e1a4c8a5835d054920b609a83bf09ca1a443499147054a1ca4244914a903b04e428f84e5228e12c41524387804e159436b86f10ec645341c383e506aa0dda40bc2ed05a5204e28584c49023001c732862f1c61203e1088090901702cc89a4801800e197478e8eea8ff735541a48de685670b1c159867921bd1fde0158fee856319e413582b08fe7081405280888e4b111421d8a708df3001c0348f2903e61a5a363c00701a2399479486968cf717ac2c990468c3b252416a45ad800e010474d45a980360f7476290e7080d0e662808398892b05cc5f742a9a13e067c72c86c680b7371460d82111af901663388ff080af448c332829117f901562f686070c65012e19980338bda1af2018ce3925bd00be3029328801b39642d640098fca1dcc9574007809600bc5f28007001219bc3358bcf001a00c45e98bd904ce2f9c98682dd071100c6017800d000e2f945e7867900ae016c94c91ad0bf6180c2ff87b317ce231c45d88e1127a24e42c58ed3033a139434a400d86360c7c7518bd28013012c0178be5000e125412a82670b52002418f8853001a3b4476c8724801b19ec0178267112214c40038be510a61a1412a87e12376222a004c04b092a095401782670b52002400386f90062003494c9315113100360178be50cf200349888870806300cc025849504aa00bc13385a90cf600245f2805500b2016c30c82490062094c2ce8bcf001a370c43640338096125412a802f04ce16a4004805500b2187412987f3049200c40068dc4806316a40178007006200cc1c482dd05511fce017861d0aba2f940038725253221c237cc255005e099c2d48be5000e17ec30185ff0e4a4c6437c885f10e2216c769886c8e4b099c44c861d11291be60038f331e1e1fa43d8461d8cf217b42c5884f1ce916a6004802f17ca001c43b889f063e4a6498c85fb0c0617fc47f895d11d63b4c4a94495809600240178679000e49e418d800d0d0a3a9419a889f03fa16a437c848112390e261248f2d1db100360178be5066a21da004c4f10656179c0178be50cf2001c004800d10c61a149108fa124da2e2c44589170c062444356826711b614e43328ed30919012e025881d09e2202a025c007005e2f943fb86850d5e19ec5ec88110ff614c4337825b092a205c76c87e12376202a01acf2d1dc500be1c4861d005e13ec407402f8e4a0e2430e802f0096001c3f988170af2415440987d120a638e476c87f6805f177c337800709f61fcc19486b50fb21dcc407802f006a200440b8409086e4aba407c8011a72203c276880a8097177c357866f000e015c02a804b005e00d42bb84fb0fe60ca435a87d90ee620042048437255e205c2f7908a904f17ec30f461d8712207430e8577071212543928007102e3e2496f93051001187633a861d00b2414c5e6461d8712204c1c48495000e17fc1c48725005e00d476887e50f4e1dcc40b85d70af2336c30e84370812200224aca9710390e263928007104e067c1c484951b3e2a5c41689531da21f943d385e1119634e45d8482d9b3e001c19687d11c723b442788910892b1c9441383270712067c337853100ae016417a8495105a215c2f7886309e24b6443b482d806600d46ca4495800e1a8c0188033006a12521c4c8270e4a067c416805500b2094c1c444958d0a0b7c39e8c9b092a36021c4c19f064e19bc003838910e240c43d88e390e6d0e261938837203e25740038841129a3b441c4924b1131210682985770a8a1e5472c909f113220f6101833920f520de0cf83270cde) (ReplayFast.packedGroup 6 0x428a14bc14316fd069e3308800834b19e414b4047807e39ca000c8df0e0a1bcc39081a7034a011c0004e878b921704217475d87561d742264d0b8aa63a2a662c13909c9231e12c831d0cda231a433c61123a112b6790834f022e0494256455b82e2219a0cac5370ab648ac00e8195204931166228d0b02e63312742c47f0d163f72606c019181934be0cb81ca935310e44d449a5888a2692610c0c300d130661ec860f085d303600b827697b715e455e4bb9808607a40344a75832a06d222fc25905530c8c154445988be11640344a5d8b7a16dc01f80450869284e3378673142521f6610887d0416084460c487d90fa30324d2c43b13491e6e02c879b1c89272e108854113011c963928a75151d1c963928a63087e29724e4cd191a52186c69740f18b7e16dc07849c1803e008413b49b793c2095c51149b184623d4c2e949a7a6260aaa4c6c3331c9d216e42d92668b3b0b645dc81e90b3926064c089c909e226da4c0c1771396393c18d8333131a1e2c4db41778f3a05dc27f89c109d226da0bbc9b1136e1e740bb89c10a022f6c4d341778f7626040c1817702863b344c64e578aee365e33c82eb0d2d361e0a986ba97b7120c1e88ecd0f7626344c0814304b6040c34584e70f0e47da2d8c6730b611c4e12c831d05f105de08181770e263c5c7ea4969a2ca3b624adc05d05e9248e12b86a50906246e08187c10e7e403248ac26505d60aba487c5790a89155e2fd81fd04920c7c7aa84c520761ecc2ab49098ce6096498c48fd8c22080c19c81c9201e249477f807f048123a60328fc6918b340c1f58bfa918307bc0fa82ae91730a740d748898bda181c3184875804e02d4373484982360e9c25484d69013176c3b985570b691ffe29b86770cc91fbe13282aa846f34c411b47af826a44ea3d1c1eb05551e7e3608793a5c21f823bec5890ef319dc34b47758cea162c6b990cf243a39d434a83c302761b1a17dc64d05f513160fe85fb049249fc10b43e180f602620e3c1f303ca2f6a084c60f243a3b3c1cb8fb3038e07a40848cfd07c23ed421a83c5018a361c03441099f663b3c0f481c7072e183c90e8e57098a4a84084812f18ae39cc21a473390ca10ba252c3db06c90a2e14584f109491a1e26d8f3e8c03009c01582490425152606584748a8f11bc7b844a585161294460866b0a8e22242a48d971011152676689228a8f19ac40480270056179c0fe8fab23020862252c32b10110a2e460828b094a3e243ff84ef1011129654b8f89094a231412485470636393a2a3cf89004e00ac01682130e5e1d843c78f7b117112962778e4f004e00ac18d84a50bc21e7c399821304922452252cf7b12110a2e46087ef0516133c26d88fd0d0e151c4ad881b094a25044878e3511d225a41c28ea70efa3ea2252c02b005a19bc2f1854b0eea12922a3c4db099e206c47e88c10d0e151c47483851ed215243bc872e8a930924013802b04260c7c193889d10923b4492989688a8f0924013802b0a8e250430087e50e62084c0168b37063e227448d84ef119217cc147c3d912c50a2e460828f0515151e2a3909d2171151e2eb8546851f3bec4b485ff005a18043f287e30fc21e9c3b987390a92256c3c78941051e15dc743428f923619dc015802909de23243c98875245e1a6c42482dd051d1e4e1ec85f31c9200b459b881b1e66258c44e478f8cde424a2a4c02b005a243c30489410cde17842a488c90aee4312300cefb1da225a2145c7930c0221d43d289410f1e1cec14588490cf21a523c7c66f005600b43d38ebf0a950a2e015802905be095c339828a8c0323043c7860111fa1e4c3d187a58cee1a52147c673051e0c9c40d47a3a45e212434387ef128215e44ad869d05de0bb46b187a30f4a2324277891a8f4b1ebc36289688f47250401687a48c031e4c46088e90c0200b43d1895b256e3cfc5cb8969128219e434088490d821e963f287a71c8a206a3d1c793118215e44a08677172d1e3e46088e90f263a143f7878f128219dc71a8b9712d21e9447e478f9d361e543c787c71d4623f23c9c8c111d200b401585771d2a250475188fd0f8e1e8c3c98e989d473a9443a8ea30fca3f7c8d789689d4700ac0168ea29d7f178c40d4ea58c0200b401587bb12d21a0436087e51d471e9c74c4e9b805600b474cc66f0a913a562bb88e91182164c742c95b1d0a3a5443a47a58f4a1f1a74ac7bb12d2180474a8ede9d0b23a446086011d0a25a476c8e958fca1dcc743cec110353a168d788fd0f52246a73fd2a32305254607191cc921f164c74c44a5805a00a426784db094a11fc47e4547805600b42bc85469183243c73f895109de3e244604d8b851a362c10c4e7f89e2243a73bc32906422772159c12d056514d629a82850e422d4638288de800f001c5a84991800e2642739c0071e5d39b600391688d13001c3444e6b800e4cda732c0072291395e00390069c6b001c96d4dc3800e3c4a1b9c00706e5365600392068867001c2194d81800e48ca1cac007072919fe003867e9af7001c8e74d71800e39aa6b1c0071e9d357e0038f449a87001c8cb4d39800e45ca698c0071e51345e0038e649a2b001c84a4d01800e3f8a67ec0071ead33860038f5a9937001c6b84c97800e325a469c00711a521be003886e9737001c5cd47b9800e1ee23e5c0070f95315e0038ed497fb))) (q (q (ReplayFast.packedGroup 6 0x2e141e1887e970b09045c2851f09c21aac7c6827793a209da7c6c6ab224a058461d86b71e263df61248f79932e13c44cf4f639d9a0cda61dc13523ea0dfc7d7801f0ffe0a6407d4b8584821aac8328d1104ee08b23e9c679053e1a5a13bc675066a2542120c2770a02147c120867525b216e46418f7887bf1f4c1ef817102de30ea43bc0c910ee1be25becca916b712846e7424184ee138c270851f0c322d6c0b290290192478400786f90cf209025adc2770a3a147c28086ab02ca01dc7bc91111ec6314c8418b5b170a05c45be4f6389c2147428f86ab0c323df47ca861b1f1a3d8a7cacf7d0c323d947c6d0ef21053d967b289c89efb35bc5c490829ef30594741c07719a720e46228c4f02e6334a13bc61920ca39741298276884b1aac21287bb1d0509de30c8e5d1ee2141c92e8613045a05dc33a92d9066a0ccc0b285bd0b7e2ea4814842f0036005c977848d04ee15ac11d4f71878611ea629cd6f18a627227b4c6650d2e0a445e64d118c3214e429b8ba115353356888812f1906447c1e38a9a986f30dc41c834919e1314e0b88c74988b05c40b78c42986f3114629817102de30da629cc5302ea335266ec0c30df1316e66e8c5b02ea3442789cf131a313d761b2866522460b2c6ca869700a241e27adc59100d135be6b78d409b730d146dc4ccb8c36332a7abc279066d0d66204907107b20efc488835908553d3e1ec85f50809021611d80850b9641327a4c07901313d168cd87829e5f102400d83dd1f813cb6071829b03621994010848c980709248444c01977208cc0694bfd8cc2197c5fe410f81ba043a5ffcc0317fe0d0c6004c8180723202794c3bf06ba452a743ce5d20c537867948408990704bc6414c2183e6308260ec34918392b7e8768e8695472a8c56f8aa308762aea641c6ab2251304e6418c129b8f0ee41cf4dbb83e646e2151d11f054605326a8c615047534be62b842e999735446e383491bc1322e3369316982f006466542c183ce0b046974c05982e3012640c03d1b75304e6098c810232322a6e5cdcb0692379260bc0b9182d301660b80bd016a30125fac0290056009c5fa4e7b8036479a13bd1fb1cf6065e0cb82cb04ed3ca61e1888e9e4b0f642174d57896e15d2648cc910942355a665c01d029932262df930a97fb03bc5fe4c498a76484213fc15902aa09fa1efcc4902e6332a1cec431085a0f7c1ce47ab8072322213fc7ab04fd34ce0b78d20990704746414ce5981a0532644c03d007633925edcbdb157512560b7849490471c740d147ab90460a041418d3284ff1eac645827f191109063cb83370c2a0794101833d04813c860608b029e3b3504632817319d13c4e6a0816f19d10216042814c9e2331bc6aa817319f13bfe05b80ab18e93bb605b80bb180d3a6e05d8e9a9827047c08e811519ad304660883451825255e617895718e93bae881808d00da31c2610c03f18413b86151809898731854926400b801630e276acd411b8a3b261a28dbc9d073a0c8bf4ebf856e0ba2711ce231c560ea470f4e2387660e947114ea78cf20bc434d4d3d927a1b4260bcd3d016602ec60b4d3d97fe02dc69e4ea598ea05cc6814c838246045c6414ea3807e02fc0344e9b815a31d274cc1eb03e20aba6ccc3bd1b313a560c3818900d139f628b8dd29b33032c6cc488f911e11ea739c5bb0b9a10125c0c6c30cd22e0272ac0a301a51536121854c9c2f184490e4deb9a52359c0b78d028a9b360c1a383431a9508162a685f681070814041823a999f05cc6674de983ae0b926d1c0431b4536ee01b8c3c9b57035c0824da99a1205cc63f4da5841e255a6d1cd390046064473c4d998546454a5b9c03d16e53636065847a810b021411d4d878bde4b4a6a6c6771ca9352662e86f09a7f04bc2724d25827244ea2bec3ab0af90b36166810a9a27352469f83431a99343633c829b0cc90ace73e82b29993332468681df03a236a2686ccc91b4607546dd4cc983a607840ee8da4997f36ac0e88dbc800700dc20683a5000531760f09228988f09b46704c418042363261cccc91a1a05cc623400b801605c40b78c38859b12d4166455b98ba156c0b78c4098bb344c2ad8c5c990f39c49a8818a985319d493e82528d6f321c1f683e9185105de33a81770d6e16dc366851f0d321a540fa81370cfa32fa0bbc177026e062c33e805f197f1eec17a4ca598ca34640ba8ce8990f385c1f78c2e990b13a44cb4c2b98ca10346e84177985605dc33a86990d6e3dec2fa9248985719d46c341778cea05dc5fbc6cf0b6e1ada5eacbf3081a30aa0bbc6750d3204e435b8f7b0d7617d478c818b02be0cd40ae805f019e06dc0bb8e17185e367465f933d1bd60a0c1f7897082ef3dec33a86b70d3204e40c5805f0d760cd40db80c101520ccc0ae86a90d2e16e4846815f1e322f540bb8c85041a2fdc6524c85995219d435b85b70d9a1aec18d85f50b7249f47c6869902fa1aa46628f271d221c9412a81fd05f239643ab8bf7041a0d425fbc4a11b3105de0bb8c8517ee12846f44bf797ee303e0ec81dd1af92fde167811f17ee303c63881751a49303e1d5836d05c92fde2508cfa97ab2fdc2508c2880b7016c6078bd4990b30d46438175190938f633791ba864b0c940fe85e726360be26e1c1431dca39647e48e3c96ff19dc6e1452d89b614b2400c6790a72) (ReplayFast.packedGroup 6 0x8d411883fc93933acc75b8826934f269c61383e91859269e1f683ef1c2908e62db85bf0471266e18883408e6730643994973a122188a462c5d70bba2602399c3d920ba1ccc20447d39d9635b23e6c7d315ee473400f837a8ef3016c81a427f9ade27246298f650c3609fa365d0290f9a0262309cd6d1b061284661455b97ae23622a7c6931875150e1e192fc893f02d405b8dd286bb231467d41a585d624540d2835d0535110e7de8db28783176475c93168537474c821877884ff05c463d4163823a048c655407980f21e7206ac55b1a5901e60b1807902aa03540b1807901be04d407d827f0f5e13941e1840884ff147427084091e5e3d143d089490299081635586cb048103560b1807902aa058c03c80d501be3b3497340d580f2058c06f813501f619e4355861901aa184c28090651cba13947b88e65078e2b7c217836319050356102853d0a7201e40b180df026a03ec0ab85370cc20a6c17880d50e521a4c876919b0a0e147413f429b8cf2269c34b420582c601e406f86ab040a0a9476691bc840b01e40b1814f0d56110c283851d0d96037c09a80fb0cf2055c1e091170c321a5c2bb829b05561fbc3318267048208142fb8589093d0a6e33c80df053607bc3328f2d06c646f42a78f38888701e40b1814f13350f060ab8e4e877705cc679429da54a353a13fc6b70a1a240c56242418cca0c4492641cb853607bc82540ed992a12846ae40eb876a446421740d58f76072a042ccf106923c7203cc163222e1aac1dd85010a3e147427084e3053a01e403b8ecd1cf605340ac9127003a035407680eb1c9e1ffc8e98241128602147a2809721020a8c0da81cd04fe056403b854c84ff327c6098c8102b2356c64a827f192203d438286e7088602c44b98c54810b1aac27084e300f20534042824180221a4c3488fa8810b1aac03c814d01d603b403b861907821a3484082410b82150c04243c182b235ec1e0454d9a1233c21e0c54d1add0a761dd84e10a3a058c35583c10d223b3414e8f451e5e479214ec3bb0a02058c76683c10d221a4c271851d0d563f2c365848d053a19f44e88f9b209a46f4891448d9eee123214ec3bb02c6147c1e086930d223b340b68e7b23ea0a7409e86ab0c3217dc61c8b5f16ee05cc5c44f9b979a3c540f38084853b156414e833697cb0c1c788499ba22e3c421e0c6150776147c0b681630d9e0c1c7cd83bb0a3e05b41dd851f0c320f048fe90dc87830eec0b186cf060e39ec270851d0d5641340a68f2f23ea1a5c97386190a02449c2bb851f222e266c11181f30f7615d41e08f7b093f1adc5f2849f1b052f9624f8d5c93370eec0b18e7b09c214740a68f2f23ea147c973800f0a0215dc88b80d310de164435b8f9f1336264c5f289949f8b04ec2724fc1815a02cc5f943bb8c320eec72e8f7102c63e241e18cc52312419412991171f3e42227dec2b719fd3ee61858fa69b0731c40b98cfa87770eec0b18d830c320f1c2728ff70d1a1aac82680791d9a05327cfc2491e393e560cb8d509cfb19bc93d43bba4ba141c3098d830d1a058c3558619078e13947fb904d198a3e544758e7d249a4b9c21785bf077638c411d4f95860e05b273ec68d0a6e162482692e70a0e39ec92692ef1115360e72e90651f3e3a1c0b186190a0e49747ca86790cea1a443cb8159211209246b78e7d24e6360a7cac6130d563e527d4d04d18522a6a7d3c291066d3e7e7cf8e8702d93e567668f9480af015c34b4f9fa4ba058c1838e5d20ca1b2c35585071f2a3e6e33c8675066d3e5634b88eb027639942178229091b4b9c54d904c884b3a946b3433b80be0bd20b1c163084a140428f851d06761aac2708f451f3601dc7ca868d091a25427cacf4515ee3e527cdd12519a5352e6a58ce3056e34ea7cac40902d20dec3e9801f23991236071840902d20a64332835d09192bde33b85f3208e038c39486968677109427184e102c63e2428e851f0d562bdc8888fcf221e007c07387ff06f61e0c49e833a95ef109428f85011d062bda688c4090bea3dec20283db06f52bde212851f02c9109630c8e5d084a4d141e184e5198a108488a813b20ca094c61b4425a0ca397430c816304a6344430a86cf0f763f3c76690630a0e334c2138233084a17cc1e08b84867744947e7833b1d91100e2018af69d930cdc0b3454d9b0615347644cd58c363842667c1610811316e2db92aa989b0adc6f34c3f98b630fc0b88cce987f31340b78c3e848307cc66a416382c6147c1208167224a1404741816899ab032427184e11dc1058e30c90651cba094c0b14c838d2e038c15241638c3239747b8906320ca0904116867519aa141c7ca83c709ca04d40b1902919053e5630c8e5d1ee2418c5c24c8395be320c6694f8d916e233c27589209ef313ac4de48b7916e24cc27989069ec7014437c4ed58d96174a694cc751a5205d46814d09868a4a9261dc54d1da930a606486f8970b35bc4e4816f1bd63c4c30d8d08892b05c463742418d56090413b82410c321aac5c28c2902c2138461d91250a3a147c7b1867901ee0a64197829f0fa647f42bb8dbb0f76185433286cf091a088c1b0857507be125424fcf79093e3e34278929115653e365568a6b146a46fc55b4c2984822e1409a90651cba139461483c717f31f4c7b1449587d2316c1f483ef092a2fe25c2c241026a)) (q (ReplayFast.packedGroup 6 0x3b454d81a5046e057c03b8159047209fc355933b1d9a3e9a11bc0ed010a1a4c0d2822d15361a4426f84dd20ba102473982370d9a1b3c258933b22461e6414883031892452a11bc0850d2608e4076c1a5010a1a4c26f84dd0c32426407680cb1b1a419c5f88fb304e208dc44889e902c2056404a890309762ff2138c6ad112201a40b0815905e23b2211bc1a5010a186426e80ed20ce363426f909904e208dc0ac87d2846f107c99d905106123e9a076c1a501da324411640ed89be426430c80ed1e4e315482b80850f3a1aac13886910d2612c402b8f1081db021434880ed053e25443568c9e81db03b40d284df2132021426e82370d5a08b40b2845705460bc464f4237834a08dc11642718d22137c96b82c321bd08de26f84dd010a03b422b8bf104e242640d286911122234c0348165221a07b48268237083a01fc2668a71029a33f41018198846f137c84c81a502ca13740768457010a22440348c0d060e08da138c1a5010a137c84c933b1f720592076c4df21320214348861908e2315482b827701da0a7c4a840ed810a09dc34880ed04e109de2858be884e30214348869309ba09dc25a850b02ca39ec60b86910d26184c45c914a834b02143488f891ef6394c96c85bd0b6e06944e886a90d26137413882cb02be40a40ac827f08e612c425b933b06ca15bc4458291032e0ccc5d486ce85970214349827125b216dc0d289d10d521a4426f82cb04720cd419981770d9a1b3c0b284b1224612347cd42cb84e2021496c85bd0b6e0b2c897888b096e10c2165d2d90b7a16dc0d289d10d521a44165842b061610c2165c1a525b227443548691096212dc165888a84e302143488f8925b216f42db89d10d521a4c26f84dd0c32426423d805f018a09c413bc66500ae3da41618f1084e312c42599086810b02140b0808502ba4374042827102ba055c13b87d3054f069426e84b1045a333c7398c950f9909c6042861904e2194c2dc919b0d2e4d3c7b881611bc109c60428161010a05740ab827704e21f4c04286ab034a12c464a8bf884e309dc042815d02ae09c43e94277810a06941534271810a05740ab84b90a16108461b41a58d5209da0cbc50b177d02160cb8159010a08b4042819702be1aa44e892d91cea40a4669908d107d02160428f89211209246eb4085832e056425c8197034a08b40428197096212dc25c815f09be13741388f271d0509c67a281a502be1864435850b170a025404b80691e36334c8c68f13061a09c43fd430d8d5a19744608ec884e31a341ec9081158a3d747cc41a582be3e248148cd2832f065c11680850c321aa44e892d90cea16dc2de81a504e23204215912f061712cc165c2cb02c909c60d2867525b227443548085096212dc44582710597413461692e684e34b640d28085096e222c11ed12f02c9069673a92d90b7e16dc33a808513a21aa426f84dd034a08f4826833302a6053403f80d3177208ea11ed2d90b6e1b347bd84df0c320ccc0b2818b225e4d1c41f85bf0b6e0d0411d82710596302a0d2d2d90b7e16dc33a89d10d52142c74881770d9e0c0c0b2904d066a4b9c7ca4197810a10247398f4509be3e240cb84b9096a069419b823d0d1a2dda11ed00321bd069633c81a521bd065e0cb81531f1244bc6018ca4832f021420490711ce641747a284dd032e0d6448884b102ca39ec183830b210235bc60c8dcc832f0214204905d02ca065c33b868d23a639ec18386cf0473142c5bb4197810a3d1426e8f2f1ce60594826814d060e31ea042c4df09ba186484c8197010a36341f9906702b20fec11c86530cf2258c7644239832e186426e808520ce36341f9892f072602541fd80cb09be426434b823921ba258a11cc337112201a469c88c0810b065c11684df213205946488085047a194433c8bd702920c34183839b008e462420e84191d5606fc11c439b9c1e12e4788423d810a3c9c22b84df2132059426e8697177208f41868307238908f622b86971922426430c82a31cf607bc78d91d30b76223c82682af04ca0534886899b00fe3c42042c4df213205940cb80850cf20cdc1838ecd0a16383a042c61918aa137c84c816501da23ac04240ed992205946168307096a3c42042c6970c32315464884df21320e6c355823d18b61b3c846808501d908f626f909902ca137430c8c910d2e31540cb9179047a12c425c82051e210e6e26f909902ca305c34b84dd0c3211e40268c55032e142c11e8d1526260cdc1578915221a266c788423d9cf61a5c89f90430efa0e6c19b82af122a09ac538419789be426426e86190d523dec4e88f8925b239d433a8d8d08f611c42db85bf268e031464083970aea12e4748823d066a05948268ce5032e167211ec303047932ae2b189e8993f1aa419b488f911e0cda606c2f117ad2ea62588e91224644746068ba8992b1a3464a477f8b86173421a42a79d3e12d433c82a7053219943bf9088992b420414c89508b7716ec2e684069923466c5d148919122241e49984f1120d223e1e1847b0bea223a640c6a91cea3dec96c8f890b6e16e42de85bf086210d48378397268d31ee3fd8dcc98ab03149a24c538b9217042184c2d8d5a3f92613c4e9164530666658dca86b347a482e85bb06b12f5e7c4833696ef38a482c8dd696bf3dec1df8d1124912bde6838d2d02ea31f2562c367166e) (ReplayFast.packedGroup 6 0x242c22a83d9096e0c2610d842e838f282c2408ee909be142c5718309149208b42f781c716563b443f08ec72436391a184c2b50d0a0b7c7ef8f15175a1e4a050c205014102960528a9700aa09040524269807e0114216424189be1374448822d066e19e43be8c290bde417441b8630814b08140248b0b151e0c6c13480a50f162cc2102c24106660812120c241040a01543a5830919423bc4183822910890c2610282410a3608b4356926709620c2228dc0550e9622b2184c6ad22da4b3c1849080838f137c0e38605243a2ec48674241840a0ccc2d44205840a0904650805509be3bc478c84b9045213741278251091f0a8c6694241840a1fc4052c05509ba18543ce86cf096212dc7bd80a4840b090454b820486cb1824792420580aa1f4c12184f706360814148c4e9151109ae127825100d1090602a80490ca2090c18d826b040b060c0068ee680ab146c76680548143012413440558a36137c120860719423bc425884b9014219d40bb85ed00aa081431b859b0521028628d82411de212e42588ca10c0e137c05086330c6e1a342cd909b040a0a460238cd28483090428d8049151e3c9c5708b0b0636050c90b878d0f763c3c7e88a3284d3117c597424184823b3428d42418a3609a433a86ab09be0a443038ca11de217b42ce84b1048201542cd86070bda18dc0238177030620e2148c269009213a427a8f89156909ae2748a8684d3146c26f87f10c0e028427b888081433bc425b802f0962181c89586ab09be16f42df85ef24920cdc1b28679127a3a44148826b04d23d3434b848f004639ac050823a910318cc31b84e9124239ac27a846b156d1fc627b8049010916ee2de85c50c6d146e44083330b76220445c87f10a362c3445d87d11c723b7c7688ad71da62c2245dc31b203e422228dc4df09ba133c28d47f189ba137c2dd84e909e224cc11688370bde1fc245cc3331171220645d85bb152e1b6c475888115022c3476f87e10db24a1c84448eb863623ac440c881045923ae2788a9124323db236dc4df09ba133c274851b8a3613dc56e87c30459146e0c18edf0fce1b6c27b851b124210dc11685ef106e182c31a48bb8b762a5c45cc7d3111f3d84599488b8d461a047c78ed091031f0c57184f115ad20fe2788a76906f17bc2c98e6b08d6025c20e47fba0ba18d23e9c4f7184d1dd617880688b7716ec0248775156a13d4585477589d249da39ac4f515a1194659884e9164116ee7c485a9809216a40428b2e8b5313c427b8b0a8977096c12c89d888bf13c458540ed8bc6117a042c4e9163d01260428049050e03b42e485b9166e0d9c1ff8bdf166e0d9c29b85390ca6186426e84df06b23984186850d1545110e481893a8853030c7a1821a883b20dc2024277a3523482024c619010a012433a84dd1c6209dc1acc03f19b909de30c80850092137433a827706b212c425c84b71ef6029478843598c32021402484dd0cea09dc71885a90ba109de71880cd1ec64baa052c6750d521fec7308e7503e2015a024c27706b212dc25c80850e9603b425384bb0eea08840528225083a055c0ac87ab007e102c30c91cb237236ec5fa81cd03e23c6c34b8e230b76304c32886570cf23bb402486e70852066419b87350e1a17dc0a483e5004637241aa92b32266110c65e830b19fd107604284bb083a030c110803f010a186471884dd107e1be225dc35909721074042874b1e210d6613b80ed097605641ac822c897702143a587d304ee03b425d861708560f64116441d810a09dc076841d096e08a444a822c883b03b413b80850e9608a421684bb0ba10b366b68c7d02e234b213bc22d010a1d2c076831b04ee12c425c850b1d9a1854367822919a6107473d91d30be619dc10242778e961e743e682771c1e1e7411485d1025e12ec16693350cce2b942ab8ae290af29245938b2b0eda2712422c4b919a520fe32b8679172520de1ed92048ff708ac11185748f9b38a428b8d6c8b77387c6da8cab1c5510760ac840881db186404283c320d23e24076421f843e08ac2e940eda136186407687fb083a16ec788441d8c3202141e18b9f213603b43fd8f11007e1074934877d89be09fa3bac2251d9d03b630c80851c621fec84d8619010a0f0c5cf8f2701a2088c76787cd096e16ec076877502ae0c1c151834103d6245419b47758eea1df444889e91a2e158c6d447cd8ba203441e1803f0f991fee25c8e0f097612e430c8085078641a45cf83d90452396a3e6c41d24d21be23cccc5723fd1df63be8c4b02e633323bec17102de30f22d4c4b917d216a23bac7d30b7620e2363c9d10459184e7ba85d1a5c635b22ddc42118a916a61668e0e8b3b1aac09782cda0fa0b322abc5fb179d123604a85a88867198c45d4431a33620da11ec3a50479107e05b888088331a9491e42c78bbe2e02159c2c7056510062f687748737176c2ab43938086215a1c3c32f12d50c3656f8c52861704546d543038c124b02165c12b1e310a9e0558386853f0cbc219427f87861b1a138c0b3108908f605b8bae846f17446a141a594ce15e454a40ed9a76339c0b98c62810b137c26e80850d261a440d280ed153608b4448823702be056404b88d304e2437c5c2423781da06940428693046e08b41ec8a9b09ba0d6473982a723d2100499d888b1f7208f211ccdcd19aa382211bc0850d26))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b45ac8efb0d9e40845b58c1d02c92d6642586530d2e24b45ac8b6b82b2101a5acc0a51096194c34b852b09c200940b2865f0cc2143c18680bf139a0c3c077484b8b8216e431b80a509c243ba012c4db0049101e59b83670a6e305a0cbcb370a6e065a052d34b166e0d9c2e485b91096101c0528b58909716e45b581610d7a2e640658133014a194c34a889110952e660528b83966e0d9c2dc878316b34b6411649d1974a0d1c5e248f789860442414d19f1cf102969a5852f170620a405285b902ae055459b83670b9214bc2038539026647e41758e3717321af417885370ca61a547a385771f0e36146b1853917b222a627d888189e222c2414c52f0ca61a54414816d03ea3d1c29b85391f0e11bc4e880a50fba0cdc17982a28fbb1f7461648298a5e194c34a8f470a6e14e47c38467110202922d6cb370a6e22a41b688f6814b194c34c852f105204cc29b85390ca61a547a381f51f0e11bc6b185ad014920a63298699105205925a3c0cb013120a629780cb0cbe198432986951e8e07d42d680ef139a100a11ecb3706ce20a45dd8b4716b208f45db496f92de40ac8164c379cda0cda616c32f1cda014402782f48fbb198473683070fb9309e0f78ba096bb07bc1554a5994b22d7260ec0770805306630b8e7e97ff014c026847a922b24545ff4c178a1a4d4c4c04c1383c2074c0ec8d74958b2b1465f48bb8d5a0c4c76a47939b62313467c43df87be0fa461f4127824e22ec3c98d468093012403c4c119942142a5b9c1d516e5186e30d8e00981b136c7fc4c0b8cea1af40128698980711742924bf99a1e13224a3c5bf128d0fd630491870c6d0d6e1fa835a97eb1ab492a4bcf891609d407744c78caa131a5dfc0d712512ef630d8450824f049409344d7973e15c2226c3b1089a3cec26b4baf89be13740344bad8b1235325d4c6851e6a399a5cfc58f1eb5135e1d884d692b7017c4ad4b93833e178c10c460585be416a200c60508012e162f592f0970319ec58b4477890611da5abc76508a1065633b8194911714cc4454b4ba15e188c04583c9257d164633c8b4a871f183c1c7858f0add07060e085910ae12d2e3ba869886bf0d7c0434b49a3be3cca598c9b50e4628f2180c25906012c9636186b50bce2602572c5c507fd266e345825b178109ce4cd8d12840f081c139819892b3378c67b82b71b5d10d62e0895908692b8613682d48b8b16f42e2863095bf195434b4417882e4ac2485c90b1aa5266e4cd8ddb06923702562c1d303ba369a560cfc10156317a042c4f701092a8e474909894e307740ef8ddc867724d4474833b08f5285e0f681ae832b31040ca49d98326467a03ac06f00ea2fca187c041025a234c0884209a0ee0c3c10480ef0045270e7a9862d043526de0678e708ff717bc3fd49a58d32195c16b499b868e36e24b5cc7702e234aa485c90b1a66334249ec68f0cc924ee98f8dcc922b30441a38c1c921705bc67b490798da33dc0b98d52897712ec4db4903933226944e148eb996a380a463c4a11981049e08d812719ad22ee091811719d922e624183d1219122b69568f79142d002600492de80e301cc03885b4911f19e4851488181963d223c9c11919bd06a60d482aa8a2b16fc11d405580aa1a2428a80550ca616e435c8b370f26125c5de451580aa2f8c28a8b8888ef17ec23b84e680ab393c02a486381f6326a42bc66b262d21162bb90c08e93179c3a448399dde1f8436c901e864b392436c8324906f37c424d8cac8eeb0bcc3ba47f18caa1a523e9ce6b0d291f0e235846500d11e1603292bc8efb077c37346dba67235ac2898d668b6316c44318d688b63145428b8e24851f032c1f040558db60a3c02a85b115f22ccc59785fb1d7a1f943b98b33138a49cc66c86791f49015602a828f8656422202ac5b1045a2be45998683161a120c02a9273051e2b8c1e892890fc23b1c98184e6851f17bc147464187a21e1494445b18a12168e6b685151c5901562d88055052201542d1831f211116c627b80548b4737f428a8d4e80ab16c43c985a300aa2a422d1cf610eda13c457786410cd6168c7fa8a3c8ca3166441b45b18f261df43288af914162c345998683090609642d8465189e219444fe4793a4ca1df6548876d89e22a0239ac3411c1d1b6e2848dfe8ca32bbc4638b0e8b5313dc39a43098c12115418487c28b3b414431b451b966e0fbc1f48b488103031404042ad9c4238bc2b18db684830f0c8b7405596962cca012c02513a20152102c4e909ea2ad20e3c69321b9065e592836d157d0096012890700aa16a426e90f109be08b42e485b90ca6065c86b86f8832f17042dc86330c6e2d5c84540a186b2011c31b40259122071c02a86530b52137426f8e6d004a3bc425c80a106b21d2c2014025838e0154736832f0cbe14e429d865309be137401283590e961df4614830d02ca3a7c0cb402580aa009436d85a8838f22442d4805509be0904050c5c10b720282052c03f080502863198693055a437202ac0a506660814483805509be081405280a1038e328477887bf1c6a12dc8568f15005e3a3c111851b211213c48138a3d160e1db44fe451b90ae282a0e3c20501420c6c44781c7161a26d433585e711762e2c3e88b091c723b4c217cedf15ad071e2788055040a0294050888f0d5a10bc19781c6885f18242778ac10bde) (ReplayFast.packedGroup 6 0xb7c75686b50b3e168436087e30e722f04249828885530aa45554aa7955213a45534b63863e2d8a5b5c4f1154d2da62fd82490bba07f47aa903f0f6647c428b862296cf4b7c71d8b63830647c25acc5e70d692d3690f8a66968326ec03c89be966f0cac7d582491db90fde3f187b087e30fdc1f885a895ff251c11d4ae9878e171499540ef80da03ba157c2af05ad24c67d787fe8bcb17944984ac1843e18da54dc6730a6208f2201c48b038a100a2efc5e50bbe2ac252cc4ab19460edc096869d0e82105449e49d1945a152455949cd865e25321dbcd37076e08fc7288ca28e13183c7da90bd072e1c242458c56939731643bd49c399fa1a3a4d8c31d1211065635485f1032926463d38bb492c715dc21d85fd0c41254610186049293174445dc0c51ee9001e00388ba927b001c836492d800e2fd2495c00716f1248e003893c9187001c4e148b7800e3432184c00706110a3e003828e911f001c447421f800e087a2cec0070b3922b6003912880af001c02b4877800e320a425c007187120ee0038d3c8567001c1594083800e020a41ac00713610f8600383e09053001c4a84473800e11ca1fec00707f9207600389628fbb001c97d4081800e02023e3c00720891e66003881c8f07001c99d477b800e437a3b7c00725ad1b2e003924c875f001c1d746c7800e45da35ec00724c11ae6003916c8d1f001c4a44689800e42b203dc00700f5086e003821a8ccb001c88d4661800e413232fc00722410a4e00382928ca7001c89142a5800e0a9231ac007228d181600390d48983001c26045d3800e41f22e5c00721051726003908c8b83001c84045bf800e400a2dcc00720a1038e00380e2897b001c25e45ad800e3a422d4c0070ba515f600386648a933a143bd87c68a8717bc867453d86ae0e2a29dc5fb0bfe2cfa29cc5bf0b8e18c229bc1130222005c02e80a68853001c214451ba0a6299a13bc2771aa5143632b8698898b001c347847281df0eac077444387662ef221ac31d0c09105e20b842c880f1444456440384d21e621f5cc0d18150d6e0458ac086b30c8472141c78232071a186c31f098901f603e835a8483147412042a78caa3ca20e0c611038100de01b82a68553178c154429f8cf20a7a157c2231801000e0588002850f00a42be423d8d16248a0e3c1d31d7d065e095909881df0fac05b91390ede1142068c0dd22b5029606883c31a61028645b8f8d1eb213e44584007814a001c050852301dd02860778b3706ce1e0c050803f014a0c3402280070a3e2f7452c83e9114d03be0508871000d0286052800723922e0c05085b90d7a1a2400380a50272198432984e103121be407781c70556065a077c5c1000e029427081890a3e1b34050868911a60d045e540a5966e125c5f140a1800e2cdc0ae84a116d9022618e884c800f022407785370a7a001c33080a1233e0aaa050c0a1014a00448e680ef16ce194c003869715fe0294050803f061a022459b836716c620cc11e883b050e1e0c418428781de194c003869715fe10e45ef423d814203bc32980070d2e2bfc052803f061a20cc29c8843008a136c7808834814303bc32980070d2e2bfc04480a1166e0d9c3c185b90ca6043e35c822c814303bc32980070d2e07cc57f80a5078e47f404485b90d72170433085390a76144426d84e325de02841438c29055608f4344896e800f03bc052865302761a4c0f882af21fa043c1e180d1000e09fc7328b3706ce14dc29c850d0885043e0528693021e100c0528693055e43f40448653027603bc1ac80a50b721a4c2e0863101de07c45a04403971217042dc863117d62f7c28b892a86b330a4203410f814a1a4c15790fd0112194c09d80ef09b613841ac843505d6043c2038155080510d605284e1055e04ec07780890ca6473492880df185205a2157c08901de14dc29e866110520aba203cb370a6e2f145f58b4d13962e52157c0ef014a04ec78a8b6701121a4c8b085b90ca61ae459b83670a6e2f145b68b950a1a3cc41428a10838f170429b85b90a72194c31b8c270d2d065e4b78bc481df02244e88b8881132cdc1b382af032e1b1c15780a502ae04d432980ef09c20d642e581c70b9202244c88402855f03bc0528025166e0d9c32982af1e8a2e8c57f869707863f14233919c855f1b1c05280ef0b8216e432984e309c2071c0b28407055e18c434b80d103e21f7415142af814a03bc0e3816509c6194c27083590b724b6429c853b004a4bbc3498aff061a0a1c33082af166e14e461b85ad0a36229c46184a1070a2da2203c0a501de138c32984e106b2009420385c90a3a10d42a1440781de029427081c709c6194c1ac85b925b20094295830d0a1e01e42a441c789c2138c3298876832f05845d140ef838e029401280ef170e065a0e3c0a5032e0f0c07780252662139409781c7166e0d9c5d1815915d22ff20e3c0ef0d8d065e2dc85c1038e18d459b83670f0603bc96c8a9b0b52065a0e3c0ef014a00942e085b9078e18dc7fb84e481df194c07781c70d2e058487e84068a93146c9648ad081df029429d80250b9214dc2dc884b0a3a071c2a484691cc605643298697014a1384187865f0cc203bc4e680d48a93071c3298697125a101c29c80a5004a071c42584e10b721704319851d01961b2c2a441c7838e0292425c0a5004a1704329884b0d2e)) (q (ReplayFast.packedGroup 6 0x3754892849b1951036601d8dd5023a005c0728d1902e231946e6852d01b210846e9851901ce408406e801f174e174c96a8677227e1a72073cdd50816037400f8ba7094e174c96a844d0cee0df206cc0e51a3205c463280dd01d2039c00b801f00762e9c053806125aa1ffc1bd403b823a2e9c09781251bae37346de9117222212e4429910f1a32007c00e801701ce0374168888f02e232a46d38ac518ca00ec06c8077014e449c60d80c51ba2374c1d283ed04e103660148ba70842109c6e98dd111961c1406c8d7d0ffe06d2296c0a90176029c2108dd2824b373481084b91bad04765d381250246045c08e8dd51b7a33a46548fdb01ba44941618937096a15f2289c4ef09f62c5220ac3e10bd646421dbc1f517dd0d7e77f89571dfe3baa0f3c5131c59021e0be854c803713c4005807d0036021c33586a109f62e745b588b114c211fc71a8259156214c409687bb145904b6345891a810f0cf4650401b80fa48e2005c0872686002c00d800b09f6136c0438b970d0e4d0c34e800b025a079c29284db010e1a740968137172e1954515846d08ba11bc4698bf10ada0eda0f3c52103ce08fe2778b1483cf195451586390f72163433c84ef03ce08fa096c4db025a14ba11fced11635079e3f287a709de08fc501412d801613ec26d80870d3a2e5c32a8a2b08da11bc469812d0a5a002c33c93430d0e079c58a8a4315ba280c7ef87e50f4e08fe5da89bc83cf13bc005412d8016021c9a1801ba56e13ec2778b228017021c9a192b700fa243426d8087172e195451586790d3a4adc482852d001618e49a0846d08de234c294812d0992234c9a086390c16079c746801b23c608fc03b88bb02c908fe7918cd3047e052c1a0423f86820e540a48bce803708fc00d8021014e406a0f3c1e7038208ec11f801b228104b6096810b225a005c053821d8c1608ea005c90509b6021c5cb865514561a740f8800b025a358c297400b810e2e5c32a84db09922414296807d095610542b68223125a230c10e860506be002a20ac087172e195426d84c9120a19e433393430d0e01f425585df125a10544a8492d89b614ba482c4db010e2e5c32a8a2b0d3a4d0c343807d120a033433c81371e2a07c4333865700d216342ef82030672245e18c81532165177e2ef8e1d156e2b344fa8a6b09021a042ff8f908bbf39dc2788ab30bbe2e2a482c4db010e1a7409b8639268211b422e846f0a422fc44d8856d1209243691b8ad4920b234c52c47d591a6041c5fc452d88ba14b2043ca970b3624142cc8e95256e136c03e890d122e151c29780870c5e166c2cc8c9b1d1a30ea043c5990b220cdc31286290c5e16642cd80690b1612ac1f08087127a24b418281651d1a31ea043c591082a021c2628e9f020e05947dd8c7a810f2fe43ea8b3b010e059248bc4db121a16642cd858b17a614a46af8ca2921b11748d0490580fa2a5c45485bc9097243448993051da116f649084ef119d150e46b84ef124d01f648b8b790b7a16642cd85930a8601f494b8e95030e0104009804517f21324989907f0cc6241203ec54300fa16f42cc859b08ce14bc2928e951df2143a2a1c9170b7a166c2a1809710dd150e03e8f89122e16f42cd859909c63a8c26d857708ce150c77c8bd90a1e212c5c3c4f111b9212e022933480fb245c2de859b08ce17bc25586071df64b1403b80c900fa325c94b868d1d9a212c5c1c04119a501f66508607258a245c77884ab0bde3bec95b85bd0b32166c2bb84670a863e2428f8e9502b62f640af821f00fa13c4406832b24dd156e42e88dd0ab622125bccb79122f16f42c9891696f316f47c484ab16f22e0c020801100864a5c349868d05ae09b41328829066e4a125c1cb790b7a166c2338097192d2de62de85990b36164c7c481511d2a056c0af900f002a402c4b78b79002a44fc9374b798a3e44fc6fa84a1195d16f623385ef0c1618c2259c0250d35043e25984b1004a136c21585bd07b2043a5b6c6910ca5064673781911d41106e0128e691cea07cc5d0822308352d3663182b718852ab66a791b11a3e3b6c14e4aab8ba63aa2554c4db00f118863da862088373eb43068d56847f106c11f43999cf613fc1cc48ad98b222b24d8c0411d2526662e98112932b26d44bec4ef1331215e1cd8994886b16dc1f541ad835a19ea17dce5902860bec6e144078642215a15dc249132e09244d8898705762aa44be8a5f1342050c8d78999030610d44b8867d080d0aee1248aa912fa297c4d082a9132e0aec76689868577120c345810304b6050c80087110e7e39341a482ba9553092452f87bb134125a612c831d0bf60b7c8d6896917521d5c9044a5f8492265c4d889870f160c6c1908e4f133d27ae0a18481200126c64c68f7c918b13a44cc46b5a49628ba2d0c98d0b4219f435a482f990a266235ac2a90d061ad446289f31d661f943b9882f19b225c2417c6b5055223144f986831d661fa436e87e11c921f943b98731105e25c44cac5fb0bba0c7c0fe830d04923efc478834d0c460d440ec83b3024609c2462c6b500660c6c3c589ec8d6b26c415445a185521a0c7bd8a970cfa29945348987118a27743918249238e287c5a689c885531ad45b58aad0b42297c12c8b6b155a19d47bd82a913291ad65b5898d1559168633e89ea8b3f18f42ab42898d0a1a8433682570652) (ReplayFast.packedGroup 6 0x1d429a82d680eb024c62f800102b630d418d810518d2013c026801300a2014c50b8ee118c23aec142832b10990006000925117e6024c62f8001012231c41f7814f189e01d40828c690086318c13c82a1101e3182048c09318be00040a78c4f00ea2fcc0828c690086318c00a805301ea09e41508c6106ee08441f2809081eb4944000cbf306360114639804318c601046218013186a03d463080010376201c0d98e6918fe158c2b98843065225520ddc01500a60dec61a8041188609e446f87050ebe010c63180f518c204540498c5f008a31cc02882cf0a7e154c63f81d50ac60ea443a858700ae058630c92ea80030104621804318c62fcc07a8c610126317c026801300a2000413c8161041e06c402b8b4f04a500060208c430086318c07a8c610002201a0b0cc710082310c5f988df0dfe1c143b186f306be058424e8c7882c3148c0228c7307460414634804318c60b449988c7f094e158c29e40f5842214d2000c0411886004c028853f00020b5a049c01300a2024c16b80930082310c08b804518e6010c631804f00a200ac0e7816118e206ec9288c3501ea1c146cc88cb18e906ee0218c63012601046218bf3042214d42134161894230d49288093809e01440498c3502c23f0474d8d99094231c20b0c2790082310c0498c3511be1c140148117020a31a40228c730086318c00a8b7318fe0584630904305a231c20b0c2790082310c0498c3511be1c143908029022e0114639804318c6013c02882cf039e06340d081a311961b9c5f9853f18ea0e8c87f8c70812709e40208c43022e0414634804518e6010c631801500a60a8463081bb02c22fcc10881a1130a1c7c1d186f118e2450c0494161808205f40b041bb82fa01047e0816182aa334a082c0430082310c5a681c7050604141d38c34820b05845f98027038e01146398015020a317c1ad834307520e8c63f8c71208644fc630853f03750d0e0e380430082318c621811906fa036c1a28c4f02ae31aa082cbf3038e010c0208b4d18c6074c6218119009e0b3c0ae814f18d6313c06d8c7d020a1c1c1a180571e32148428f8c7518f20ec4839416182b605841b28c5e88430d0c02b4365868a31aa0e3c1c7050709e4009805124a230d414182d7835e31820e3c42105ae0104621804318c610841b28745038d0d960228c7318ea0e940218041169a1fb46218c7d095231e463181d302320b3c46586e718be147c43484410896111c42e887306ca216216bcc75008a31cc020804305ba310c63e84a918f2318c0e98119038e0b5c3a282650fd6232c62f851f10e1109e9288c34884301146398041188612a463c8053009e129c43f8c7c8377010c631818d0082310c5a68421186a494413c910b0e361c640dd442185060e9e380830a86fb074c15b892885a312743498c7881eb0a1446f400184220a14000407f925e1824872406b804a397202bc07f00ae00ec6a080f500d63294161c0c1046304c40c540f5995200ec6a0806b00fe3294060805720c608c203fcdd70076350402b814f195201fc632912f046101fe01d8d4100d633a40a78ca902a2306c1618dd30942373c0a98dc5022a01fc02b8ba722a2373424d86f11baa1c0c83187a101ea440413c8dbd16da256a161c03b1a82053c65491c90463126c6ea407f807601fc6a041b5818e418a092d1251fb63a7c08ec4b5111d039e210808080ff01ac67480db01ae08c468c406b8256015c7908b0300c242646e9806b18ca031c60d904100ae2c0c0638c1b025642646e98f2118ca1bec79b915080d7102c6158dd722b6130c993405780ae047403f8ce9093632a4267806b224901fe02b807f024a32a4073849f05a1039e288807f036a039c6ea81251952374c68c82c31ba20df40ad8c1b00de023c3788b9110910df61f682d0858701fc0da80e71baa14940928ca9092e373c68c806b05850b460ad8c1a858744140ba8c648463053c65441b5829e32a4092c49b023b3754073c51f1bad01fe2908dd680d737545d3806b19d23f6c74f888f097e375a035c03b1a82053c68c8131094e03f408d80db194a375c6e684ff09fa01fc118928100ee374c00b806b183603ec24f83ed1f06023c1a086f1056a1c2a03fc52100af350401dc2c3183606d40be803b1e263c746748dd72312374c073807f0a5a00e46e6811d00ae037c0ab83ed024a037c3948d7d039e0b42092c2e50e52016a02bc37d03060b0c60d817d00763c4c78e812519d2375c8c48dd301ce01fc2968039023a0fb402b8dc900be102c7ba437d839a015a168c2331b4d015e01d8ca9058606d40be8dd71e2637345d3816d16fa126c6ea87a10d261a4402b42c3807605f478e8dcd1e262e9c05f918d02aa08c46548f4907fa2d6a0dac17d00763c4c61d81b502b2306a0dac03b19d2375c0be8f1d1e26049461d8dcd060e055c65491891ba6039c03f852d0072047404581b509361b9c6ea870516fa237c5af8f56836b08cc56241258052009c65481551835039e1d883a5075637546e88dcf01b3109c25b8f728077375c0c1803b1baa039c25384bf098637440928ca9005206d41d3803d023a03643c041b5817602cc0568dd3183643cc63240d9807603646de8ac503c2303c6ec85510d31036607384bf01b22e9c7c588db0586369c0ea89231bb104965d38fdb01d3223c74f40e78076))) (q (q (ReplayFast.packedGroup 6 0x24643118249101902260038f6b0fc23b1c009843721a6191470b891280a3248445c88ec802b405c7df87f48003004c290804f009a014402982a301e20224134800111e624042798b6a8003004c290851d002a014c1bb8045007e01040008f9302e6341424b8cfa85eb23cc278890084d3004c026805309fa002c23a408980261484028804f00a6013415180f1027a119c044849f000e4b7c3f086d9092902260098453000e248404488ed23464b7a078c04f009a0044199867d24be218a044c01308ce497c4af400784d210e40788457000e022418d87bb009a014412982f512be14d441042f5809a0144129932d05ea253c439889b1032179c0fe8f330e9e3bec24e841912310bd6021803f0bb2015c1248d510ffa1fe40fc91a681130bd422b800701121eec33c932d12aa257c43c8efb085a2aa434a88ed120215dc2a442f58026001c3dd932d086e011402091af05ea01e4220832114ce2154443810319fe341499083850a02156a220c03f0002011402180411b5a37e467a8dfd095223e444388610bf2158c0ba825b1c7e101a17ac011001e0104439889b11f60c84081814d1232050c66340898f76115c0278011001e014417a8441124221e44518089109a05340a182df1a35110696184570026110401f8dff0a422ab2220c3290881001e29e801308ce1174008800f002a0f8c0a6801308ce1aac026801119423bc400383070a4214743148c9b0d3a1fc4152453d802600fc0208ef1098714846694457952e004c02680531df63e2423a4439809e004400a805308ae19f47bd885101f60dec4a58807104a067c54b8825009a01444b38253049235e42508c98882f4c84710437d809a014c54b92d906f33e2452e847484d3013c026841710bd028608c837c802702841348013009a01441bc843904a614f402b84fb14bd10e6009804d001e0054028805304a6026429e80570492297c4108f7b08710de60508013009a0054028805306f2094c02b82490986495c410453d809a014412988250a6b092402b44c3809a014464491d510d90de60508013007e0004278866b113223741bc8173166e2032009c49f12be01340228043002600fc02880010cfa3dec4238253103206bc49f819f1b3636742068c1911cd127e278891884d3013c0268269082f062c0788011001e00fc020814d19a509a613480f1082e1eec24ec42d11b22214008800f00822174081814d21762372216c045008213fc8c244178a7a03c619e8bb301e21af2134c50104d102860508ca1085a105c4778ef90a850de601f8001008a01041bc442d8142011401f80ef00010de69728cfe81df38242068e068143105c050842d093a03bc47685ed1ff622247bd88330aee238c025888516f62012077c417085a12743038b85265a1864027804d008a00540288053093e01f40058a9706f23b8448088cf12aa0e140778e1e893f105c216849d0c0e013c26185ef093e18da261c417085a12743038b850986233c45f88030bda3fec0258675106203b444144c3809e013402980511dc2005421cc3790d6d03be01f8001008a103421c8bd501de384a24eca9712d910b60508417009e013400a805100a6130c477849d0316182c03e8b85085a235a261c0a1098614d417b853d807e0004027804d008a01040288053054634a42068cff02ea349a29ac607170a010c01f833d15fe224c3fe8243093a19a41958b5902fa3b72261c4c31d9a2212261c607170a238c19086c30fa20bec46e449f9e32127601f80451ac20004020842502e6103467f40a1882e3be42a18ef9093a1abc13485010141127677c8534885b0de477086b6882f0114021803f005e105c21693351c4236dc24f88e50ac61f9415687a70b26238c24e88ed007e01142168b86893b3e2466d88a6882f105c35f807d0939105e022802f007e130c20b85770b262a5c2de888109e2212a29aca970b79130e35f84c30a5b002c28744c38d7e21aa24fced11dbe239224ecef90a15125633584f11f562032247c60f0ae911de7aa87b319b1115e4b684f1124d11360178954883700fc5c141e98c3205dc7fc86cf155201e4024841b1875043e0b4929d02d9042626d860f1f663b3c0f4810f254204bc084868d089a011c3bf8aaa889b10ac2e6877a821f3ecc1e38ecf03d2183c90e844d00d2162c25a810f08ae011c8ba85d0889b12d447a410f8caa043a083cfb31d9e07a44d8810708b21c220d4c6791a7215f200cc0191a721dd40d4444b8ce648c2223c13705e910462fe83cb08761042220c84d064220aa213cb2d1c190e9e329869886cb3f6c0b5435f9b8e417c34a435b8dba40121a1c5fb0bba09240fe8f55063e0c343d98b4a85af07740f0861e85a339248ca42839f3a299a0e7cd55092a348a03dc07b0fe5071e0b3816b0377031c0c540838106029a0d9c6790d121a6a082ce4b01eb17ec42b8ec081270f3423b409181ca3f0a03ac4c105b500060488075000231ac0208cd31e220c1c4464091820a31a40268e71000231ac0ae8c35012231f203ac00118d601d40ae8c3518fa21c4048c51f093631e203ac04105ee013c026805100a6123a000c0910642024419580750126317c00081511fda1ff2048c09318be000403a867d02a202447f688a281230c7c03a867d104101d60498c5f0002056c61a804318c60104621801300a2) (ReplayFast.packedGroup 6 0x275a10cc18f090214fc50985310d4a08642788b4513ae296c12b823d1686243c79e91d8847b275c86685311f6608f4582421989e224940c7853f168a275c59e85450ec21edc5a28925168617e459e8ec113ad063e1468f8909e228720a2c28d09e205147c48a1c828b0a3427881451f12275a0a3c4e9138d051614691a50a7e284c1f28a1b13aa1a7c4b2896104b20c742f181fd01e6085439787610e72157472240f396f607f418e8259090214c43528245048e0b9c3cd805906d60da439d873704321cc472c86e901e62e4c79982ff028e0e640a286f10e4e063c00242e7848e09142f182e7213e08643a7836b22c506f63ee89530406403c305833907ba05249458022831f06f40c7428d88ea0fac33884bb09de235446889a114da178c0cf8259064607f426285611e164c240ef821901e648fc1464561864609640cf85e30ce21cbc3b087390a961576250828c843307f4191819f0bc61594378855d0dbe08620dec561037915761cc808e828f07f41918259033e178c33888ff1b16051c04744c58af6160c5678ad309e2100456a4399864601bc1cc44bb89de12ea23ac4ef07d611d453684bb89e2263456a447596f62682084c4fd021242f21f5c4ef13ed0ede5b88bb4873307f412c88ff05fe1d3c3d384a11c890e161b38e4486630cc4727435da026028e49a80a285230f6440e40eb953200ec535807d05222a42062c0cd238214ba051c95b20fe11d409b852e807700ec79380a309de29e2051c0c500763bec3dd83e509de288c540810303060e147938efb0f76185435583e51332338c64380c700c2028c06780eb06b90e1633a822c86bf150c03284c2818b00ec7938efb0f761aac33b8999018a29e42758a7a818b10b41f280c514462a045438103030611146718aa31a05031627584f31ef62a4201dc7bb0c2a1b34367803b14ce07041af91af0d56031433b88670b123e8c520899904661a541cc851f19a503161db835f018a199c33c84bb070a14c428940c5948212541f28e530d56266452086cd098a1adc28e8b6108ea03141f58cd2898b01dc669866125050fae2fb86ca876f1b341af86ab07ca19d40bb8401148226647bd86bb1ca60edc23a851d0d3219f44ad43b787ca1adc814815919a50d7e35583e5076e0fac33a817708020d7c392847113963a946f5866125cd0fae27a8a90876f1abc2ef403b807617921afc725150900ee30a855d06be17ac2f683e524fa46bc0bb855d0c2a1b34355872508e200ec2f883eb0d9611cc6f5403b8c2a1b340bb86cf1ace1aac1db80250cca37ec1a3803b045210921dbc6ab0d321a5426293471d3a0edc264848b084a4b9c6f545ed82ee1b34283927d1ef629f403c81e90d2a4b7429745eb8cea17961af83e5097646bc11645df87ca08b225dca7f09e229e21afc5330f760d7c33386790cea0e167a0838509e6288c25d89e108fe04b21c2ca2913ce08f4544435f8a661794253855d06be1aac4cc838519fe040c2ef45e5944229bc2f289df047a19b43388a771ef629ca2f2c67d107d177e2778a228bb7168456145d78bb6175c55845d9a3d605a22e9c6570c3917363c290988b7b038c07d459189b6149a168c18316c62cdc3ac864305a1163627f86cd0b6e4b622c3c1771acd11de2fd8476899719b42f24107872e13f408481070995042627e8397021111e609784788ab3066c4784435854e15620d4c43503d1000600081a88033000400c455b80021f522a6c0011385029600080a48a8700042c8453d800234ba26bc00109ad14d60008b9e8a3300045d7420980020822261c0010fa512a6000877480ab000402a449f80021f0a135c00104d512760008650892b000474a448f80022dfa22cc00108b111ee0008b54834f00040d3447980022ec2233c00111c1115e00086f884ff000413f444d80022042220c001167510e60008e6a885b000471a437380020dca211c0011b29106e0008c46853f000414f4417800236021bec0010cfd0de60008d7086b300046b142f5800245ea11bc001046d0a8e000842284d3000477a40f180023402049c00119f902260008ce080d3000464b40538002234a028c00110dd013e0008b9a809b00043dc404580021f2a021c00117cd008e000802280830004034403f9a0a338c28c8d02802b114c28740138c0e16a2007c5fb12e5001e2eb92b88003005400782f5000e0004009803f0082130c01f8013000e000402280410996148c06a400f800e004c96c85f50bda003c2908092802b001c0008013007e01042618001007e010406a80070026148c02280410023105c716400f8002004c0278011001e19f407d8b4702c9001e009804f2132106c000c001000e2232000c0150002004c026805324b62a5c2fa847a802b000444840078112001c000813d00260134022804300a6014400a8f0f0fd203c42fa826908f23b44247894f06862052134ca9700a103c6028800100262a5c5ff40898cfa0146003813d00020d64022893310420c7c7df8b691e1e257c3f48ed108990006000808900a1024e026805306f102261be801280a30004009803f0082014404980891201024e2788013007e01044798089a66626c2028c13d000e004c028845d08a622a4490895f0126233a028c13d000e01445c380071ed61f943b98089000e180c00984370b4a0f441e588b108ce)) (q (ReplayFast.packedGroup 6 0x3d9c6fc83a5006e0c2c494870d00de028201bc02d1bf63d9c6fc83a5000232c42508df7077e331425884a7007a33d4055840d02a2308c01b8d8f02d60fe201bc3a51be60ad41df8bc9006e1a4c34881ed05262f3201bc03d19ea000465881151bbe02840f2803718d502ae09c8001038d01be01e8cf5000232c408a80290072013434980571c0202f41d9877c805b0f0c0168d1f007a33d45e4817501ce37fa016d1c9005700f414e91891bfd000606f80011bf6033c09891451bfd000606f803d19ea06d468f8001018205d46354001800231ac0da8d1f007a05d467a4001805606d468f84370002037c6ff851f02b61ebc6118df708121adc03780b7075644e41548f3701be147c0ad8c23004e04c401e8cf50072040437081cd1e32213c0208057078e29c2015c1291bfa0ec461180b707da06d468f9135007a33d401c802702361bc42b28d1f007a33d40ba8c6b1be608a411980dd00ad00060008df70056125c6fe402b80561364030823101bd00ae06f814f1a3e00046fb802d094e00f467a80391792056c61183ef1bfe147c3cc81170156377c01591350232363c3788565009e077402b400181be05a4000805b8a3e37fa000cbc901be05a44168e4f1bfe056c2588001003e473433c88b710ee119c02d90888003056c1df91d323ea0a6c33b8f1b229620a417a8f2f000105a60b48dfe836b053c06f416981be053c68f81291846009c01e8cf51bfa046c01c817518d637cc0da81d30a4205a46fd82290de202dc119805701ba15920e9c2c301bd06d65e483a107620dac6fd416980de148489b8dfa8253056c06f4117875a0e8c6fe84b71bf1037e01e8cf51a9e06d40948dfd1bfe00f467a8d4f022e00e406f8155184602cc14e8df3231208a46fd805707620fb41a48ddf0e52363c02d8de88253353c01e8cf5036a04a46fb8dff02aa1e8408780df007a1a3c973829c8253353c01e8cf503a637fc094851d1bf60fa41d58d4f015a00f467a81170072308c0b480df053a37cc11480570692377c5a987291c02016c0ef82e4825304d46ff803d19ea353c08b80391792086c6fd80bb03b2195425884e50f5e0e841dc83c71bee37e47008697005a0d5c1f481291b1e076c3aa836e83b32f240ec82411bbd076610d8dfb03b204d401e8cf51a9e045c01c8bc904aa13943d783b9078e37dc6fc8e0110ee00b41f481e10cf2105408742559a9e04d401e8cf5179213740b78d1f02aa043c33c834910ee0c446e2421b826a37fc01e8cf51a9e2f241e184e50962090410d91cd01be06d210dc1350435076609a8dff1a9e2f2428b8dfb0786139425881d9048318d415241d9826a353c28b8dfb03b2043c10dc67904fe30ea0ecc03d19ea353c0e9c155036b05bc68f40198a3249a426688290912006404941298c6a1ca2056c0bb015a37ea08fc6910f8e2aaa05cc3c31a7d02b65e480b9016602b46e28c2318d640a41f983fb043503760e88dac807b37fc09480dd1bbe090468f81d90a3e12e44bd8cb1023e3d9c6fc803d222a37ec0e98255036a308a0e9cddf03a607746d684751b8909561438d251bed09060949117029e03a2094cd4f03b2445c68f80dd1bbe05c46358df304520d2402b40dd81ba04a20ecc0dd224a03a2094d0211be502866ef81d90142363a074c0e91961037606e8cb1097203a624d8dfc81bb04a406e84bf179203a408541e5856e036e1198dac8143377c0e981e11b5a342c700402b823200e40ec802b0336147c0a7815b1a3e308c06d80ab01421b846d68f3703ca1de2055cbc9016e02ac6fd80e781ce31aa0b3c3bf048212ec0b34241848214746fd83b30d263802120c13b09ca12dc3498df9075238020b3ccf5054e32c41df816702d6353c12082a7096e37e4253811500720b74015819b077e2f1c5e48bc30f061a4434982551c02452c0ed83550dae2efc24984a30ec60e2c2af8563057105ae08a80390336147c026805702a2393c0eb8c2300b602d417284fb09ea27120b3c4b71bf204ec1df81670a3e1a4c7278e01045a05ac04b8bf11b5a15cc65544bb83360efc5e49117097212ec0b380dd1d3e3f6c21887ee854f0efc25d8d4f179203f4153813502de347c06f843101f619e434b8c3b0623308414e42a799620efc25d8d4f022e00e40cd824117920fe43498e01054e1a443fb914b0afa1c140b788df1be6347c13c8b6d062231221fcccb10336377c784904f16a1090605d80b3015a37ec6118c6b07f2090225dc51f19891036205840d22be31aa23ac2231be5105605d83a50aca372483a840d18d504860908029076221ea1f5c4ef09f62c6a1ccc61911d107be0f7855322e2410a027c1eb009d032e1e18523198901fe1fc83bd019601fc20a892e86d71484073436990461d0a0f2c1e5009d0c8e74c825285ff1a3c447834085cf05dc72780490db5091e2f98290848b2fec5f98173180d08f609186f48433088c2b84145851a051403e814509e213a454b8b32831f08dc3ee4145851a3e240a2818f09e22a720c7c4f10432063c5a28aed047a275c807813d11fa391c5a187890f4e243a11eca5b0bfa0f44240853f142614c4352823d168618440e089d7033e0c9c377873d206215dc345873b0ade2c143b583810722103c21b843f1666136c24a852e847b296c12b84810a7e284c29886a51e7a15e437487950a8a) (ReplayFast.packedGroup 6 0x46944df41dd82860c020ecc25b0906050c80087111c990246048836483a7125c2508c9283873b4476f8b19020e2b6a0dac25b09061f1497a8483252906b668e91db1a890676633817319d5064e7ed80d482d70ec48c5413b844201dc35c9028826b42c47478632824b10643f28ed081f711144d440f98b86173a03dc61700f5037e09a8a4701be005c52740df947e037c52980fb146e3bec523816b01f2037c52980fb146e140c51d8efb148e060c03c81771f0903ee06f8a53024a183430c840b0276291c55480fb1f1207a433e835c8277102c06f8a530c3214440c1843f027605ae2768a50827719d47a88586824b0494523813589d228fa092ca4d01f2037c52984ff0a022aa451f8a3b146e1ea42bb901301f713c452840f981be1e7452940df8196260406f8a27073628c42fa834281bf2634065ca5109e228fa033c31902b20c52020c06700be2304020844116b902fe00c80cb0c72153c33c80f90d32099c00c80cb128e0c5c0a5854d0c7216642a18e970b364bcc09280fb017e037a092ce79033208cc8c940f98032099c2978f8100a9032e06580f9024a094421c412584ce04cc86580190b8a09443ee8069045903c611491b28197490c065403f820600fa065c2671f6e099c73c801901963a5c2e38b8513b1032e065825101ad032e1338e8901961ab433c82290b5a47742e840cb84ce3a24078813b0032052c0b691e1019609aa078c2671d120064297850923ba08a42e840af815e3692071cf53075d006600c804785e603e44a64019808e0bc400c859b0d39011e00c82670cf21ab4023808901e215f4244849f0d5a052c34a893d087211841f14047808e3bc41ac80192132015206fce8b0362064c10e404786b2011c020845b0a0d011e23085068033099c00c8e891cf204ec05281ed008e1a4c9a083930439006601981350786099c33c86ad0afa038c092827f040647247c1814b01be1a24495800b003211ac11640df87860d8c272893d01be1a5a099c1f10f4504a665c82851b25046e13781c2823324c41bf410f8b6e145207dc84102d902460488fdb02d9034e09991f8819717bc1df83c715c9004e3558012808b0a34565401b86363c548b0896e802f005c270801b008a148c24a859b0c71011600d801709c2138c0228a97095601f4005861901f6032c31c868d0d26162c21c8c7b021e056418380d2821f1a4c63d868d115a15dc2678cd3017e0594414832f053215f423e82af0682395408780eb0252387408c811b0dd615243378ae68237290c2778a34821f13ec27882a913a22a7a07dc01b002e30ec06fc4e1095601f4349863908de05ac64d401b8236005e00b801b152e3fd49aa801722c22a5c00b8ff501bd006e00b801b05da0bbc1ac85470872130c32b8539152e14bc7fa891701cd006e087852f08ba006c00b800b0f76143a077c49b1975006e00b85250a5211bc236805301dd005e022807d00361494927846d08de300c294860b030e10e4135869d268212a45f8823b2502005c07d8f968037011454b807d0016006c22e8efb0a5e05f40c3854708721a740ce86390baa013478a838f035a13ec278866b2472059c5c58ab2835b38745f681ad09de144c1f58af5148626f433785ff08fe483c38b9303151106b61548ab7146a2b3414b85ff14d64c0c38b416789f613c419589968037011454b807d001618642a3852d0d7e3b3406b896f00360cdc0b380eb178613bc2898af5148639f44de41918d461a143cf4167855228d456489f515362ada077c0ef0d39043e34e859901df166c24a40459e7e011428e860b1709013e0778c6e808b01f45a7867b0b26059c1b88191009e14ac02281ad16ea032c087404f8cf6148c02792f2832314a434e81ed0929059e8fa8377077a1492065c00b08ba14740658167202225220b3c00b00fa138428e846f019606440b2902902ce0c3c06a419188de1384255816702d712a4348882882cf1474271846f0872002c03e835902ce05a60658dec82cf032c54b84ab014a18b431388c3051e03640b38165024a03520b3c15720223a645f2833682532bd427782a882371384271826a82332c6c2778acc822f017402f822d012e127424f85ef20ba18c2080c0bd016a30ba074c3db0845039e19b80df92de000206ec575233215c2069c66125ce034a06dcd7f1826379206cc6570d2d035e33c835e815b1a9c4cd40ab8d0a1eb202dc30500b501ee363807a8143078c0c8406f83e610e4129405b8626082201ec68f107500e6286865708ce1a5a01bc619175500ae1e38bb880030004074802d006e353c0568511007a33d40008cb1022a00a401c829d02de347c6f98dff005608a46fd805700b601bc1a485651bbe1dc4250813b1bee0efc0b386931b1e38040f684431d460fb4611406f806e353c01e8cf502de347c0158dfb1bfe0a741d283ab1bf203646fb405b83a2036a01bc05b005b00b46fd803d19ea00046588115005200dc6a7829d017637fc6f9822900ae028472e84a7096e37e41d2806f11962efc38282b511be09e44ad8c3a80df077c0ee806f1c01028601e8cf51a9e37cc14e816f1a3e08a402b82331b5a07446ff91091bf23dd420580bb000232c408a8029030630ec22786930c3501be3498dde806f37fc5c68001196212846fb83bf198a129c0168dfb007a33d406b81150052)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c33e81a309de06144f741db800e19f433a89b513fa2c1c07681a38cea3c7c76680070076298a091c68b0245061600380ed160e13bc55d41238ce218ea038c071130104164f189770686282207dc6a70bfa0f2c32586208197240c07d8993087e267205dc1fd063e1a9c2fe843f04923ac42ee87b50f7a3924396864b0dba3efc17c821707960f3c1e9835104c60984369880a815b11fc33780ac811f09242ee85fb03fa0c3423b839b207e42bc3a991a500e616141a6818506a101c60658125011e0e6c03881e1065601c415a808f0b3e0cac12485dd0bf6132c36090c70fca1fa40ed87310ee61b740fd8eb1069a0d441f682d702460ba41b4821280e3023c12485dd0bf6037c3918ed90d0a1f943f189c90e621dcc7958eb10766112405d832b1f4201c430083890c8607ec1f682e305c20af40f440bb811e049411f408f820a037c0f185dd04921a144e485fb1db21f943b98eb107661fa436e87e31e561cc4391832b1f4201c4300838906a2190c0ff81fb05c60b8405d82bd0dc23cdc38e808f0345078e2fd810501be3b643f287731d6210dc3f08e491e6617741248685139215dc76387e31e2e1c8c09280cb15922a545088fed162a04f42748e4709022c9c0f18ae68437040c257817b0702026c44a41e38cf2015c5cb80f115fa3ad444a4105824a032c12485dd0bf6041423b81e1218218f44e441058aee0494065916120a604140f081e30fa238e42fd851b0d021b020f1c32b203d041609285fb0e9207f47aa831f207e251459a8ed10e561ecc08241e1a2c22a52092c0cb049217742fd812503fa0c3423b8f5507360c7c81f90af06a20d343d980730166048c7588675004e3dbc04788bd1a9104960f081e32402049453241e3800e049454684eb15050496092889f03c3001c0f081e3064e281c27589fe83c7001c2778b67160d078600380cb0cea3dbc4f88abb064e2d9a092c0cb0bf6037c76c87e50ee63ac40928007088a13bc58341258cea001c7b78abb09d22ac2065c5fb0636086c11080cb01be1c8c94c8a1106662792065c1e104420cdc10d89451282032c18d82490bba17ec47e8b1516ce078c59a89c90b0215fc3ad8e41024a003c01a818102460f346e4422184360c6c0f0832f152a1e2c58a41db8c7e18f403882490bba17ec35186c113921f943f487310ee616d436e821711e23ac403983e7069a0d4405b81db047901c612485dd0bf61a8c5f083891db21a1417187e50fc6431c39887731e5618fc3218601042e3ac415e80b7101201c410ecc5d20c1086e18d821b0cce155a10dc20905ba17ec34b866b10890826335879083d31b844118212819707840fe831b0bba17ec0658a950cd62e2c7d090c114ce487c06f40cb83c207ec0ff85b306360cbc12485fb03c61b043f087e90db21b741a681e901960b7c80f8a1083d317ec0f186c10fca1dcc2ee82490fd21b741a682d706a206040bf89c91d620ecc39886010fc21b647638f0d056a403c47e813d03d215a437086e30e8e0ba46458b1509ce121424386d483d32cd482a8a0e83c718f4342868101be23f42ab8b3483c30c6c19983351302001c5b38a8d0f16078a022c1e11f1201140f481e5007629a20f2c27903c907a6216803b14c90116193804483c309e417b81e117ae3aea0f2c24900ae18543dd8e311e2a07a20f0c2f7152e3dec0f08ac704f213ac0f141e1952e001c17382491e06015a06ec5f101ba44f45d640ef8f4e487c2a240dd8b1215cc86d8eae81471a940da4007800e163405180790146001c96c85b70d9a14747c486751ef6394c4c68e4f152e19f4077821b0cfa001c7bd86751f122a5c4c680ef0d52028c41492d90b6e1b3428e8e530b1a22b40bb816520520f7a051d2d90b6e001c33a8bf7152e163477d81771f123dec33e86a90a5e3fe480983c501463e1c1d382c501ba0d842ba40ef93e629a456380ed133901161998000806303bc4638e18800f3e2433e80071ef60784022820900622a5c4c685a113022b1c0f28a6484133e2454b898d0b4225c44f989dd03cb4d0c2bb8476806326340038f8903c23dec33e80451f12393c54b85a106364d0c2bb80310f16261a018cb7b0a8a29a4018879483c313bc00341c98c162b02003cf7b131a2a5c33e8f8903c607244c6867d1ef6078c0f080071c9e0c6c54b817d1f12079496f8c0d06b61fa2003cf89000e14bc26d8a971c9e0c6c4c681e58cfa3dec0f181e5039326ec0e48a0083cb078c0f085a104124b7c4f0898913221f920f0c1e11409001e54b867d1ef626340f18007140a26fc54591a51641078e0f189fe800f4b642ea8f89131a2a5c33e8f7b000e26ec5008b13039307945434007886e08744c08975131225a44bf92df0fca1dcc95780070aee072210ec5fb086e092475880570f66470471c8f550382408a10dc1590d6d0826104839b16260794500420992ea24244d641e5876e469455a41c9a0a626e20e2d29f1f3a07141ca41a38346084a03ac265100238cc0e480750865074e0e98d590936323a0f1c98115060964353827903fa427c3a7874d1e1e39643f4875703c62c1c5b18b13006610045eb8b1115623b442f48b1708963bc4578850324822b620f1ca8303c609240f241e383c6079654b8b1283c73e2455885d71302427c1cd874f162e1dcc77d8aa92026258c56c41e19516) (ReplayFast.packedGroup 6 0x1c59f41e3800e276a0f0c0071439076e00389fa8353001c50141a7800e25e20d1c0071549067e0038ad08333001c55b4195800e28d20c9c00713e906160038a6a82ef001c5664169800e23220b2c007133d051e00389bc828b001c4d94135800e26aa092c0071389048e003898e8233001c4e74109800e274a082c007162903ee0038ac881e702d47af40e991d6125c24d8cb281cf09947fe9125240503760039262819709b419c82d4817711f47f44091800e260c278897e80930424767839709fa100a018c07d1b0e182c2f78203034e0ebc1ee80310c62102431b80970092019c053822301220c5c11b8151033202fc5a790b08123361c2858409060e057c16640318bde182c10181a70d5a023c03e8d8708d616e405d833d106a142c01883070122064c0b24091860e361c285846b16062bda018c203062e02442e8814f20c600c205dc07d1b0e3044707408f9b0e06f404740938c1610e41358632811f023c7fa804a811f023c03e860b0bde4194049868d0d2218cc31884790ba5024e30585ef012602ec34980a50c6102ee2f78b4f091a1a5c24e844d025e0ffc074861c812717bc3dd807d1b0e141430586330c6e1a4c0b4408f8f7601f46c3860b0bde12ac5a78d9f091a023c232846b00a6024c2d485b91e96142c3a0802520c61762049c0070c16367c047846b08ca014c2f78b4f091a12ac1008093111e0cdc4b781350176137c28c826b087207da05dc4ab0bde2d3c24682010126223c3058d9f011e11ac23280530d3a49bc286849d1d3e37bc11782d4811f361c2f7863107fe102431b90e303e612747a580970a32156a025c00701cd012630585ef034e0cf40334045800e422201fc03f008a30541058c08808b08441078d76807f36246df820d183d00ce0f38e28801b001c0818a5a8013012434c40079f12001c0198a97137613bc4ce40079f1201140198009001a3c9c30c8007019611c401f40458066001c4ca403f8012060c2c3400980120036019803f000e26bc27489ac801319d40228033000e1aa402589b50306023c2fa920124be3dbc54b897513120c6c4dd800d25be1d5c3d987e1069e392416e8713096607e42d3857700124aec21b89a31e9e3bdc30b83fc811f001c4da84f5132d012e02286750066001c277804b24be3dbc18d878b09d2262a025c0071189011601989bf000e051a019cf89152e0114019804b040a00cc022804b007e02ec27a8007154e298479381fd063e2ae42fd84771eaa023c2bb872b1562156475740bb8066011402584f5115622bc53080bb153d012e33a803f000e1aa45778aaf15022c2c2f486a703fa0c7c1cd8249161e3c9c0d48ad708e20b741e585fd087603ec32585770eb21d9c3ce9013069611cc01283bb0821011676680330096492c01f800701ba03cc5538ab5145a0aec2ee87230d0a3b644f689c90fca105c02283870aee1dcc0a58ab1038a42e455940f3807e00cc925804b01ba001c2f484f515de2c2c51e82490e461a1476c89fd13921f9420b8045070e15dc3b9814b024a071485c8b0881bb001c58784f5157100ce2778032808b17c414f4033890200fc0038aa70066011427489ef14c60cd498a831f03fa2afc06e8a2f1e663c3c3f48ed9020903760fe8007063e3fcc175819b035223c4561872b0bf63c1a022c4e9009600fc0038aa7006627bc55f8417027a01147668ac2808b001c96f87e50fc21dcc7638cd91c8e15dc5508fb3087a2f6a019c007006613a40258abf1d9a2b0c39186b4806713a406e804503fa19cc193803f000e2a9c24086a5157a00cc55d8a97157e03cc0cd8eaf0aee11dc082cac31e4e47cc55040f38576001c947853303fa09641938d91042a0b7439781a917821a045614033800e22cc45a867501ba01140fe82590ce60c9c01f8aa70a7e178c0cf8b7b01e636442bb8bdb05ba2afc259803281bb011413c800709d2100406e8abf234a2aea022c32704f200fc0038aa714c60114533840101ba29a453281e516ce0512022c00714c60c9c082804514da2a5c5b38a68820b471c534867504f200cc01286950aee15143778795143e38e43dd8ed1028903be2988122807f03bc08284e9007d03b618f9212807f3e2401f81191ef6129c07684d1030a05dc5894185823200fc7bd80ed09a219d472984a7030a06544f68a0106da01e470c419582ee0cc4543417782ee01e48354185807e13d44f68997066a0c7c00040eda62a13d44f6403f952e1aa413c8675023205dc253800701da2d047fc87bb115a25fc19d803e81db19d402281e51d9a03b454341199ef619f45028b17157226fc0038279033e046459084450492015c7818e8f1b3904664df8b1700960edc545410581de19d42538f1f09ea1682077c4a7000e19d433e81191ef6076c077804b1e3e176c0ca8105136a2c1c1db8a80820b129c00381190cea3c7c27785da81df129c07781950b4217d408240ef894e001c07785db09de26d4585839b0346492c54040ef800e19d47b7925f06362424546898b151e06148e3929314ce03bc3f241db800e2c3c0a28b28820b129c0038a0d032a168492f81048347001c2778b30832b001c27789fc830b001c549898b13c62a3c3918a24823319f433a84a70d523c7c0c285f11cd215540ca833306ee04643dd89c0830b001c33a8f1f03b625f40ed80070cea)) (q (ReplayFast.packedGroup 6 0x5f402b81011c5e01f449c8d0716ee4cfc1d9805e81431b441a0406b80520bb401ec4e1092900b6014851f1c1d00a684d8e870d2604e478c8639005206ec0c5912f015200f433c8057059e03e4035802d05d62aac7048e11184a33e41d981df004e083c11c805f946603fc126403d8272062c014895b0d220094025841b216500a6014802d004a3a1a014c1390052062a001cdb718fa341c6618e2f055a38a471081d5022a000a014c0c7019e0184014867905d61a4c01e86ab24a6017c330814d1e5e08b202fc02905d61a4c01e92530da21aac33c831b0272017c2be8295038d017e2588e86807b033c06680c70cf20c6c42783410d5a1a3c7f682670406053c330814b12ba00f411d80a106c2368a01ec0570c2e4174285803c80531a4c09c906300c2256c34882bf05d21ab474387830b7a013442782cf00ae330c7178c7d0316077c014805f019e031c1598e291862341c1d9806d041e045407941678042024418f82a68253054c0a78836824f04a4000409b8722132204bc455012d01f6983851d0a3e359a028c4370b2101260108051008a13c401f866b00fa1f4471c8edf1da23bbc4d189b9135a041c024809108ba3e844dd407d89e219ac022802109f64c5c4cb807d137501462788050812f1aac7788ca10bde3f340e440518f760144048897505be19b401080970fae1f6c79586dd013631444da409b92ea40548d789ac812f008498b8b25085a26ea028c09100a22624022866b2586441c4d6406980420002028c0b700430cac010804480870c6c8b0404180823a9a010c1851d9a0ca4195802109e225d2010c021063606140b38fed008e099c02189cd0556053c295837903d609ca021c2f106f214ac0c48051008500860c2831b1fda04f410180470cf2005c35886b3065600844a68e5f05e2059c1bc809b02a2025c034409b833605b482e840902fa1254975836703de45f41ba823b1302026c2a587950e1e05e2010c1850636011c010816705e23fb40aa814f02921ab41bc8409086214ba010c185063645847f68155029e05240a586ad0cf2011c3bd820304ce0cac1558167004207ac61d402187ca099c15586ad06f2417420481ef06fa06cc0d88e8b1d02143c39980210f56244407891d3074224546028cc9024e0b920e5c13d0c8106de22c84db09fa149c1c68494830b0c8419584f11311029e97480a6815b14c405640b1816205e202ec06500ba137c2a140e188ba012205fc6790095023e19780be81171dcc39882490b6616ac1e883d7042e3ac49168ec080eb06142788a6080b33b141b9403f807e2a2c02c8a4504b607a478289be80b301d402c8a0503d200fc54583210c16365c2478577162e0b1c1b3808f01c101d60f4803f15162c8433589bf244209245228057036e2c74829844d00b228140f4803f15160c84590866b137e488452281b7163a38cc12484070fb21cc40fe82170116099402b87d11cb219e407090711ce6417420480750452197c26082fd188a2cda0dbc1e9007e2a2c02c8a05164219ac4df9221148a395c94840e1a47207a205bc32f000100fe02c8a05065e00fc0f44059937e072c3e88e5900b2427c545405983d20ca40e587d70e7202dc522825705be016458b80e1036d02de8b0831b065e28144df88fd163a02dc0f4866d201e054c19c826d0d5a0a9486d80e1164209242fc83c1086e19dc16985bf05b61f24177910f0ede149c2d88b0e854b458447e8b1d065e281415280b7937e2c5c05b91c716410a960f49161065e281433689bf11fa2c740708b21252219dc2bb85bf086a1a520dbc1e9164226fc336922514890386305848e816f26fc0e587d70e7202dc52287d11cb22c5c84f80e1036e2a2a0e5c32d03d106de3ec87d70f4e1ce405b8a452356403c0a581490046254c5da8ab881c326fc13c81b721b629d440b80e106722a2a070c1e90cda47b205bc1e9065219b412b82df206201640cd8b80807f488c000403d986238a41f6820f105d00360068230805700ac0c48e5c8057056c831805109c204c40ae802b0caa196c33185bd0952010456f402ba0c644940ae805109c2147c09880b70cae1974070845710ee16f4152802b0b2e072c01e888f05fe00fc4ac8090816f418c0a7815d0a3e148c288830b1c5230c45f48d2d07da02dc2e091351c5e1bdc1d98b568617147c2918051061604cc7db804a86172ddc5f485c0860307e412d8214822f1f741a040dd81ba262c195823e81bb0c8406e4007800e045a00dc00700350be60038bec81d7001c07542f5800e14ea042c00701090ba6003896e834b001c0d242e7800e2e3a171c00713d10b860038a5485ab001c95442cd800e459a116c00704590b160038e1c8587001c7a042bd800e3ba215cc007164d0ade003891e855f001c46642a7800e28a214fc00714850a7600389f88537001c5974299800e2c32149c00711410a3e003889c851b001c5444287800e2bd2142c007163509fe0038a1884df001c524426b800e282a12cc007165509560038b3284a3001c51c4241800e296a11fc007152108f60038af8846f001c5714231800e2c12117c007153908860038b00842b001c52b4213800e2ce2108c00715d508360038ad48417001c5a24205800e275a100c007103d07fe003881a83f3001c54c41f7800e2b720f4c0071645079e0038b1e83cb) (ReplayFast.packedGroup 6 0x20e30c80828017002c02641c78392013204ac0950099070e1fa804c83832e1402641b58ff601320d9c5bb009901b6036804c83631274026405f80be01320d5c6191b75068630c91ca833f361c026419b8c321e5a0c7c6192371061e30c91c0830b4bcc026416d860601320b5c67b0099056e9a0804c82ab186432c402f805e01320a6c953009904ee965804c826f4b3c026412d885a0132094c85b0099049e35c804c82431efc02641158c3241e2087cd9f00990426769804c820f328402641019ae6013207fc56d009903e6255804c81ef3bc402640ef8b260132073c58b00990396317804c81a718ac02640d18c4a0132064c60b0099031e304804c818b181c02640c18bde013205ec6191c6102d6235804c8167115402640af88ba0132055c24f009902a6232804c814318dc026409b8c72013204cc29904de08f41358a9b0571001e00b8006812b1824574406d87b201b2046c0211715021691c82f8808f0cbc0234083818a094a03ec257025901de214808280db17bc184405f8bde167202cc5f303560162026c08500be01b403b804d0cd613c40268eef0fc21b647d589ba80db01b47668a8700be3f2c23f804d0cd60cfc97b405f80da017c579406b85d6039a02fc05f00d601de590806d89e2013202fc04d0042017c278806d03861f8436c901f009101b602684f100be00843358a33216e0a245438a01065e099c26d8047008206dc56d80ab009101ae8d7805f88be0136026806c80a71a3c20b847d25fd0136035804d235e082c02981e50d020bd402f84db1fea09fc0f38077067207e2035c04d235e082c02981e50d020bd402f84db1fea09fc0f3806b03f201de18e8f7e80d701348d7820b00a6079476887e50f4e017c26d8ff504fe079c356826d021213bc193819f00d62b8417682ef06f214bc094900e80d709fc0268e9f01d232dc1b384bf1c8a1ffc109405383ce017c026810704220f448d7820b0c06136c035864700a614bc21b80770702103c3b38ec709ce050c47e81f880ef38cc02f405389b6061c0c485350fe21a74029839101360b242b9406b80be0134083821103ce46bc10592890fca1dac1e8860309b601ac29784370c9e103a035c05f030e062429a905280bf013410a91af04161a1402f806b04fe01dc10892890fc63cac99281b9030e062403e81e50c22135a03ec2570d0a079c03dc53316c901de035827f00be01348d7820b09b608540f384fd030e34dc1cb81e505ea1204299819080d7013426d867900ba2e5c34c81f500d606dc108406b809a136c33c8699172e07d402f91af0416085434281e725121f8403b84950b1e165410982c51c79017e02691af0416085434284db03ce017c2978211086e180c1e892890d921f943f1876b1e56103c1c0806b201a09fc33c8fe700ef085434281e7009a193418081cb082d01ae07e8175099211f4320404d80f601341058efb00d901360f3806b03f2013409e82210ea201da035c1e700fa01ec110804d027a01ac10a87bb04161a0c36287e11d8e434c1e6819f0212114c1e4929b0f2a0ce48b08feb103a056413f85f308120e14109407d80d608543dd85090672383a03dc04d027a0884108807b041622e40f3407b80d61eec10a40779f7e0422026c06b042a01343dd820a809b079c02682210ea201ac10a900f03f203b4084404d80d608540a1804c80db021414d406b856a01dc1058ecd00da01aa03bc2b500f607e41fb8f1700ed01ee110807b1fda079c09e84e9053611fc345864104221b1427787e30fce067c78b871508a6086a03dc22104fe405479583f680ef28cc1108ed7053601ec03b821080f728cc1108efb04160a5c0f340779e563bf40dc8f1702061a2c23f8e85015a12bc0f2821307024cba036cefb0422088451981e707a23b3435281030d1607e40da878725e901ae110829b146607e476b87771c923ccc084405f89b613f4294404f894e4c042b3404da01e07e201ec03d17a20c6c027805f00d60554026928501ca0ac48c7813b1e2101ae18d805f02da013c07b806b1fd64b9a035c04f00be35541a28de7184a0a848db8d9301ee02cc13c8c6f00da0234378871f034236c446d8f1080bf00f40a78cb9019a126c2138e0e809f017c0a7804e80bf35541a28de701a6013e174804d99720c6c86c91b3009a379c1a282811aaa054401e8021191a46dc0d3404d863600f48d990d9004207c40d78127034e46dc0648f49031e1e5a01ec057009a3094107803d063624ec6aa804f0312383c2888057016a008c70681370a4238241f6841f07621bdc3b284510472125c23d8e04809f015c0268c25016a009c01e831b127635540118e0d026e39c44db80c11c120b3c63780af0de21bb479b8a151c1e4104205804f00be04840b58cb901a233e202fcbd103ae077c0e88d931c2236c42a8856b20be0b0425e404d807a0c6c49d8d55004638340ad849b197100f62108de6805b120c07740299e22445c0e740238052008c0f6803c804700a426d806b005a00a428f80a100d600a480c813909c206245f884950a461a4c026802b0a3e05f435681c10516017c0af8151004640a404c810f00f601da011cfb704ea0a2c10182070d5a14441f2809500460d5403b840b0c2e0ff402b8e1b1c5e01f46d080bd0a821d7203bc0771b8e000a02fc495039a406429186390a3e))) (q (q (ReplayFast.packedGroup 6 0x434c82f10106015c1248347024605140ec8146801300347668015009619e4004823f001a3b34274828c80130124335879105ba00840044015801a012c02280df04b619e41249195063e39643ab834d05ba00260048000801b0034278803e801b021402582050492015c01e800d086e014c29786790a560054356832f04ce03c409985ad033603842874015807a0f941028511045e0b9c01f81fd0902050c00a405380a600f40c4804b015a028c132810b02ba0722056c32f04ce042a051c24102fa08bc452820480a7015c1248204801b003401ec25509d200fa006c04b001a014c042803d0682382426d846308d2150a01ec08500a6012c19782671fda00041028149007a092448e8057017a03c4099810b06f21092029c04b014649d402940a3807e120428883e501590036051800d046211fc288803f015b012c1029275045e0b9c0a181fd002b03b43e7808b0e9d0036051800b001a02b480c8fcf0a52005429740ad9a06005468340a387ca0212025c04b01460084015804881473b341028155005700ac000409d853a09443918134810f09ac992826e806f00dc8c2407d84d21022029c0850f7600ec029807505320a7c14382d500fa0e6408884d100f2341203ec2990016111403c8e2709a20a1a01dc05300f2002c06f803b058601d4143879d0a0207dc2fe847f00fa04143d28fb10aee1524142407d8d16096c298866f015a1ba45a4807d0dd61f043b4879509aa134c39f809d0bc2261477e407589de002a029d1af0459002e005822c80a30cf4083400b80a2002c10680171d9a01d4170819901be0ad412d92c3055201e4241868b01464004333873f00a61a62028c051001648da028c66b1d9a01d406f92210091002e02884f700150146005805109e22aba029c2dd2011014600b800b009b19ac06d400b845a0abc00582a90d06013403a80170bf61b043f287e10fd21cc43b98e490dba03d40b2404d802e0aec0268053032a17ec005803505ba458419c900f0196055c0a4810d238602f4653404d80a6010c0ca400b82b2064c0058199009a014c0ca80871dc61f943f087731c92485403a9161201e054c0b280511d61021e0cc84fd03460f440ac81930016014c0ca81630d5a09b447e900f02ee04f404381650d021e54487864101f611f43ff4163833201d41708fff1c8d0566029819524ea01d40cc81590f15014e0b382a900a601362fd85ff0c0605dc02681a280a706643428e670fc6014c0b1807502b23dfa0b1c16705523cac0cc868502c6064c12b8b6f03723b3c03d817682c7059c15482b5065e099c02384db008206da029c1991cce1f8476381a300a6058c97c8fec82c7059c154819302c6002a029ce4902ce0aa40cc82b500ea4854029819282cf05b473381690346066414b83d102ce01d20b4c16d1cce1f8c795901503261f9c38a8f170fc2040c2058199052e3f4c03a81671fda16bc1eb83d5027a39340bd81810d0a0abc0b484992376097412f80050dfa027a0b6c5ab03320a5c03a87b102cf1f8c3f08f2b1d8e405486993030325058e391816480a7120476381950d0a0f44320805305c10566010831f02c9055601081e1064e081208ec0c10809046e8a78160805300a429740e187b247bc39940df81c2046c06f811d00f20094034411d81be3fd408d86790d320b74104809082373b3408d87bb054e0a7c12892170f1a3c3c076809081bf041c06f811d067a03aa08ec7bb002e13dc0aa40df8f76047409680df0042005c36187d105f613dc51e411d85ee1eec08d829f04a202440b381fd090247ca08dc7bb023a3bec08d815589e228f208dc11d02363b3477d84ed14460b44022411d9df609bc274829e8237046c04b8efb09ee047208dc097020e065414f811b067a00ea08eca2f09e628f204bc0f70a063bec04b411b823a0554345811b0cce028a0aacefb1e4e025c619840b02aa0b34275819482ab13cc2768a2e823b3bec7938097055213c4275823c8237120c0a1825b20021cfc3bb9009214e3f4a08ac865085605b488c410b8266058206dc0210aad030e2848906810f3b9471c92ed09cd01be0d481050a8a051a027c5fb201e0ce447e826d009e336408c40398cf20474555402b809609247668057017a000c19c826d201e05240a9802b03e205540c78e0f1e2200a4887915b021a020c4098895045900ae05e802b05a6046c0df8227044a061c70780290a5e456c29e850a80570b641128f108007092402b804b1d9a02f478a80031c6e00ac7dd815902ae054c6aa8c2502c63c447078181004e030c0d58225034244248c480db1b621e4c6c98e23031a4b32015c04b0492015c00180bd1c6e04f47668f1500d20004193803d03c6078411182290bf6073c04385771a96457434e8f1909b6076a001c04b040602f478a86ad00720c64111822b0dca0c5c037869d039600940888cd31e32472428f802b09c20a2c1ce839f000501be05e806f03e601840668cd30b923f6c3bd810b0cee007c89f811511ee3e5a01cc0bd0cae036401c877b0356334a0e7cec31dc5073606082910379072e115821881c33b34025404d81c2013204bc0970099045e08b804c811f023c02641bd837a0132049c093009900c6018804c800f001c026401980320132009c0130099005e00b804c81c7038c02641c98c320c8a06bc0d70099) (ReplayFast.packedGroup 6 0x2c3c00984f104a9007e27c84eb050d004e06f800100a20004161802b00521aac0968107003e009c075825b005a04140a381f7232a178c0fe874f0f4e13d400580c1005e0a1490583c9038e004c10f80a9016a056c049857700ba01ba017c0ff04460402016c4e9005700a40008017053212040138237024a3b3406e9259047d00a60008107067a000400b84f701be03743b684f10052096c000801709ee007c335812d0d422c1c4da919503fa1d3c3a680070f4e1cc4015824301563c2c28c80d713f900ae0008017025a2c1c06080c5020204ec58485771fae124490640298002005c1164027800203dc281801f8002005c07b8507012e08b2007c0cf001d00761018015001e00040068005002e062c0328e71003a143400b831702a2006a00ec001000a005c0c5815f002a003c032801b845a030420e80ef036900560078001001a001400b818b00ca39c4000869d01a6000406481c10d5a005400583e106fe269a00ac001029a44fc018400f8002003400280171ce2003c072869c801f00040068005002e39c434e80050002003400b8e71031604ac35685cd0262011c07780d1216242146878e0f008a003c43e805f00fe129402d400f8d5a000418283f1006100160008017000208b401381bd005200ac00d91250002003400780f7045a009c76d8113002a04447f6801f003a045c0328063035e35940b5802f06f6074c02282e312d6001404c85e709320232015c001045a009c06086ad0852038c06480a08053003c00085070a1204840968097011e002c27d8098801f003c44b402781820a4200dc00101ee03540068907060e015200ac5371db609da006c00d0002005405980af04590056000800d018e1ab40e0801502520254005801b134e031c81492a70385006e06383b5005e045200ac001002e003e7668508801b000400781070a1e005c72e8e87001a404409780a704ed003e0008017001e0ce47e7400f8002141c7438e5d0d5a184c11680d5018208d41198076801b242c7ba80c28013269c0054005857a00fc5948a4b15f6271c0168a0c8007088c817874b05962692000c009000600040488ed90fce1c543f08ec70fc63c5c342800d000a003c19782671fda011c09e814709de12042748e470016049409a84530436051426d80410029003e00480030002024476c87e31e56003400281a7202a051400784db024a13a40a3400f81223b643f18f2b034e40540a28685201a4c940dc825705be080c3f486dd0fc23b1c3f2876b0bf6006c121800f069e0c6c0a38027013a0f4472380fd027a05d418b84130cc63fa2013c1471d9e01ec08c400f81fa17ec0be818302de05cc0928147001e04d430b923509fa08ec01b85268037024476c87e31e561a1480680fd202a051416f87e90dba1f943b585fb06a649140be816f02e604940a3800f026a48d403a400f87a2190405d84128003001493a800f000600340a38001003600940a284cf00121a0c2fd8ee30fc63c5c77980fd09061fa436e84ad0fc23b1c3f287731e1a0014136800d000607fc100820311fa0ce4807804f01960464033813d0afe0b742c08c2509ce00d403980f28037000400485fb001a000c0a38ee30fc23b1c3f287a7000a006c121883d0672403c08c813d02ae13bc72380e9001604d41b382470f1e01c200dc0090bf600340018147001e069c002826d006a0b7447e8339019604641698e9f090219cc44590db04f609f464e40018002003e0218004800700241248027000617ec0e785771dc61f943b98eb1086e015c34e852f03e20582001c01b0492001400486bf00ae003c05e811b06364584088800301e214242e84027800a00a402180268053001400780090bf6006c0068ee30fc63c5c267831b064e00a40d481e31fa6076a014c01b1f9e001413380090bf61afc00d8ee30fca1dcc75884370492015c078810b026617440cd850f01c209141f6800a8037092400286ad004e0c6c00d84db00ae458408d80030d1203c401c85d08037092401380090bf6073c2bb800500ae1a743f880bd0d1e006a013c00f0009005627e81b708b2402c0a78590801f02dc015400d804200243358556800b0024002800f09de0032007c04d051900362788009000a003c0c0817f030617ec02981cf1dc61f943b98eb1076610dc3f486dd0fc23b1c3b587310aee002c2ee824905260a3c240800d069a022c16b84e71b921b840a0813f02e209c42098217070207ec36a8383050500360048005030608fc0be805304921afc18d82e9068a003400a83410a560bc402b818f0051005617582e8801b05f44a19285001a05f400486bf06823f6c0ce92e70359003e00485fb1dc61fa436e805304920d44174867906a60b743ef81ce801b250c2bb87ef20a601640d240058bf60034024820103fe051c277878b028612047718fff09d2139c24287e50fc21f9c90b85a507ae1dcc4f587150c92098413180050dfa1dc4007824b068e027c0bc400f801e209c9138181016100362fd82490bba1d2423b8f55061a0e6c18f81fd0eae1ecc013878b215e0d441a68eb1056e01cc0bf8181043900260068ecd0012005400584fb0075005600680df056a3b3400492c300f2012c01e801480a70124091403d8cf21a6434a82f105e60de4297818902be01f200ac00d1d9a037c15a8009258601e4025867900d2)) (q (ReplayFast.packedGroup 4 0x268a780030002001404d8185006604e434682a30362394c00440078006000407c8005000e065c861809b0b9600ca003c013000e002c0078734801700140198013001a1cd2003c0030002001400382ef004626dc0dd809b0366039c82f811d0016004400f400780020054003801c802b02fc6438e5d0d31000e00a801900360334165902f190e000c705401b800a168c3e683c3014a113406c84e5025e187200ac015003300040028007030635b4581874b098e321a00ac0130002001c00a8734800b000400980270052001400c8aef136a008441c4019805213c4002c013005600142848299005a0cbc0238019031606ec78c8061003500b601684ef005d00b6135823d229e09bc223901902060b7c677402b8026009c01584f115de2a0477787e1064a0112015c299047a08fc018829703ba050c12c826f04d61d44035831b1ed900a6014802b053200b411f803104b2042411b92171fb2043c1374031847e17fc34080dd1efd00b60158299005a1ab424086790d1e099c20b8089091604f40a5803104b21a0427786410016049c11b403181ce0712016c26b090200b412c85330bfe0644277826f005f0734005402d81fe04240dc82371dbe1f8c795810f010d00ae33584f1136a00842f38b59011a1f445848e39021210ba014c013004f) (ReplayFast.packedGroup 2 0xc00080168007000407c8003045a04dc03680ef1d02001a001c0050005001e000819e800b004c2854003800203e400280070f9a168c1e18081000602e42e84003800203e400280070f9a168c1e18081000600942e884b5023e30ea003c007001226dc0cb91c91a69))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28514 : (runProg 6 (evenMask 217) (s28514,get4 s28514 0) p28514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h87 h96 h106 h109 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28514 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5393 u109 109),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1972 u110 110),Z6782,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2818 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4368,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R Z5559 u109 109),Z1300,Z1300⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7038,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z500 15),Z4616,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1473 u31 31),Z5812,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2435,(R Z7280 u47 47),Z2435,Z2435⟩,Z3413⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5096 u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1765,(R (R Z6292 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2673,Z7514,Z2673,Z2673⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1158 87),Z5420,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2012,(R Z6845 u47 47),Z2012,Z2012⟩,⟨Z2882,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u87 Z310 87),Z4415,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1328,Z5656,Z1328,Z1328⟩,⟨(R u46 (R u42 Z2154 42) 46),Z7088,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z4644 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R Z5834 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2489,(R (R Z7367 u31 31) u47 47),Z2489,Z2489⟩,Z3493⟩,⟨⟨Z885,(R Z5137 u86 86),Z885,Z885⟩,⟨Z1818,(R Z6458 u31 31),Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4294,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1181 87),(R Z5484 u109 109),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2039,(R Z6914 u47 47),Z2039,Z2039⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z365 68),Z4493,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨Z2230,(R (R Z7166 u64 64) u128 128),Z2230,Z2230⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u15 Z614 15),Z4685,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5865,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,(R (R Z7433 u64 64) u128 128),Z2576,Z2576⟩,Z3575⟩,⟨⟨(R u87 Z950 87),(R Z5172 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1860 68),Z6564,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z7649 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4336,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),(R Z5524 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2066,(R (R Z6958 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z421 65),Z4530,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1399 32),Z5734,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2285 124),(R Z7199 u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3351⟩,⟨⟨(R u78 Z695 78),Z4717,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1700 65),(R (R Z6100 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,(R (R Z7473 u64 64) u128 128),Z2622,Z2622⟩,Z3641⟩,⟨⟨(R u4 Z990 4),(R Z5332 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R (R Z6672 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R Z7699 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4157 u86 86) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z5399,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),(R Z6797 u31 31),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2835 117),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z225,(R Z4389 u109 109),Z225,Z225⟩,⟨Z1311,(R Z5564 u109 109),Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z7068,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z535,(R Z4625 u109 109),Z535,Z535⟩,⟨Z1478,(R Z5818 u109 109),Z1478,Z1478⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z7292 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3424⟩,⟨⟨(R u78 Z799 78),(R (R Z5107 u86 86) u109 109),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1788,(R (R Z6346 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u124 Z2694 124),(R Z7522 u31 31),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4258,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1163 87),Z5429,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2023,(R (R Z6862 u64 64) u128 128),Z2023,Z2023⟩,⟨Z2897,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z334,Z4480,Z334,Z334⟩,⟨Z1335,Z5673,Z1335,Z1335⟩,⟨Z2198,(R (R Z7117 u64 64) u128 128),Z2198,Z2198⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z574 68),Z4650,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),Z5842,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3505⟩,⟨⟨Z892,(R Z5144 u86 86),Z892,Z892⟩,⟨(R u4 Z1828 4),Z6494,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z7586,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4305,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1197 32),Z5492,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z6924,Z2046,Z2046⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z372 68),Z4505,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,Z5696,Z1375,Z1375⟩,⟨(R Z2239 u123 123),(R Z7179 u31 31),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u78 Z631 78),Z4690,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1623 32),Z6006,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2584,(R Z7441 u47 47),Z2584,Z2584⟩,Z3589⟩,⟨⟨(R u87 Z961 87),(R Z5181 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,(R (R Z6568 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R Z7655 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4344,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z5528,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,(R (R Z6991 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z428 65),Z4545,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u60 60),Z5742,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 (R u42 Z2349 42) 46),(R (R Z7237 u64 64) u128 128),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,Z3357⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4729,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u42 Z1720 42),Z6142,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2639,(R Z7480 u47 47),Z2639,Z2639⟩,Z3683⟩,⟨⟨(R u68 Z1006 68),Z5339,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1935 46),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2763 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4166 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,Z5406,Z1093,Z1093⟩,⟨(R Z2001 u47 47),Z6818,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4398,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1315,Z5570,Z1315,Z1315⟩,⟨(R u46 (R u42 Z2141 42) 46),Z7076,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z544 u79 79),(R Z4630 u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1485,(R Z5823 u109 109),Z1485,Z1485⟩,⟨Z2454,Z7301,Z2454,Z2454⟩,Z3462⟩,⟨⟨(R u65 Z840 65),(R Z5114 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6364,Z1799,Z1799⟩,⟨(R u124 Z2701 124),(R Z7531 u31 31),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4268,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1169 87),Z5448,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2027,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2027,Z2027⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z341 4),(R Z4484 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,(R Z5681 u109 109),Z1339,Z1339⟩,⟨Z2216,(R (R Z7136 u64 64) u128 128),Z2216,Z2216⟩,(R u46 Z3177 46)⟩,⟨⟨(R u68 Z583 68),Z4666,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,Z5849,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7400,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨(R Z913 u86 86),(R Z5159 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),(R (R Z6532 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4312,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1218 87),Z5497,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2056,Z6932,Z2056,Z2056⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z379 68),Z4509,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1384,Z5703,Z1384,Z1384⟩,⟨(R u42 Z2243 42),(R Z7185 u47 47),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u78 Z680 78),Z4701,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6034,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2601,(R Z7455 u31 31),Z2601,Z2601⟩,Z3595⟩,⟨⟨(R u4 Z976 4),(R Z5186 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4354,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1277 121),Z5535,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2077,(R (R Z7015 u64 64) u128 128),Z2077,Z2077⟩,(R u57 Z2955 57)⟩,⟨⟨Z440,(R Z4590 u109 109),Z440,Z440⟩,⟨(R u124 Z1435 124),(R Z5790 u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 (R u42 Z2354 42) 46),(R (R Z7247 u64 64) u128 128),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,Z3375⟩,⟨⟨(R u15 Z707 15),(R Z5076 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1741,Z6170,Z1741,Z1741⟩,⟨(R Z2661 u123 123),Z7490,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3691⟩,⟨⟨(R u68 Z1013 68),Z5357,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z6717,Z1951,Z1951⟩,⟨(R u117 Z2784 117),(R Z7736 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4176 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5413,Z1101,Z1101⟩,⟨Z2007,(R Z6826 u47 47),Z2007,Z2007⟩,⟨Z2859,(R (R Z7811 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z277 u86 86),Z4406,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1320,Z5582,Z1320,Z1320⟩,⟨(R u46 (R u42 Z2148 42) 46),Z7083,(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z4636 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1499,(R Z5828 u109 109),Z1499,Z1499⟩,⟨Z2472,(R (R Z7342 u64 64) u128 128),Z2472,Z2472⟩,Z3477⟩,⟨⟨Z859,(R Z5131 u86 86),Z859,Z859⟩,⟨Z1813,Z6410,Z1813,Z1813⟩,⟨(R u124 Z2709 124),(R (R Z7545 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4286,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1177 87),Z5462,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,(R Z6908 u31 31),Z2032,Z2032⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z351 4),Z4489,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1363 u31 31),(R Z5686 u109 109),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2222,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2222,Z2222⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z590 68),Z4674,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u87 Z1590 87),Z5858,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩,⟨⟨Z917,(R (R Z5167 u86 86) u109 109),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6544,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z7640 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4324,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z5505,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z6938,Z2061,Z2061⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z392 1),Z4520,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u123 123),(R Z5726 u109 109),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2273,(R Z7193 u31 31),Z2273,Z2273⟩,Z3331⟩,⟨⟨(R u78 Z686 78),Z4708,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1689 65),Z6062,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z7463,Z2610,Z2610⟩,Z3615⟩,⟨⟨(R u4 Z984 4),(R Z5319 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R (R Z6650 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4364,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R Z5551 u109 109),Z1288,Z1288⟩,⟨Z2081,(R (R Z7030 u64 64) u128 128),Z2081,Z2081⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u78 Z478 78),Z4604,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1469 u31 31),Z5800,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u46 Z2362 46),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3382⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5086 u86 86),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1761,(R (R Z6232 u64 64) u128 128),Z1761,Z1761⟩,⟨Z2667,Z7504,Z2667,Z2667⟩,Z3719⟩,⟨⟨Z1023,Z5371,Z1023,Z1023⟩,⟨Z1963,Z6758,Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4132 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4144 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5395 u109 109),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1973,Z6783,Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z7771 u31 31),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4376,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R Z5560 u109 109),Z1302,Z1302⟩,⟨(R u57 Z2095 57),Z7042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z512 15),Z4620,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1474,Z5813,Z1474,Z1474⟩,⟨Z2444,(R (R Z7282 u64 64) u128 128),Z2444,Z2444⟩,Z3415⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5100 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1777,(R Z6314 u31 31),Z1777,Z1777⟩,⟨Z2678,Z7515,Z2678,Z2678⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1160 87),(R Z5423 u109 109),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2013,(R (R Z6847 u64 64) u128 128),Z2013,Z2013⟩,⟨(R Z2883 u64 64),(R (R Z7832 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u87 Z317 87),Z4416,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1329,Z5657,Z1329,Z1329⟩,⟨(R u46 (R u42 Z2155 42) 46),Z7093,(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z563 4),(R Z4645 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,(R Z5837 u109 109),Z1505,Z1505⟩,⟨Z2498,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2498,Z2498⟩,Z3495⟩,⟨⟨Z888,(R (R Z5140 u86 86) u109 109),Z888,Z888⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2723 53),Z7567,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4296,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z5486 u109 109),Z1182,Z1182⟩,⟨Z2040,(R (R Z6916 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z366 68),Z4496,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1370,Z5692,Z1370,Z1370⟩,⟨Z2233,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2233,Z2233⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u15 Z615 15),Z4686,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1617 32),Z5868,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2581,Z7434,Z2581,Z2581⟩,Z3582⟩,⟨⟨(R u87 Z954 87),(R Z5174 u86 86),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1862 68),(R (R Z6565 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z7650,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4338 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),Z5525,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2067,(R (R Z6970 u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1400 32),Z5736,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2287 124),(R (R Z7201 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3352⟩,⟨⟨(R u78 Z699 78),Z4718,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1703 65),Z6114,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z7476 u47 47),Z2623,Z2623⟩,Z3642⟩,⟨⟨(R u68 Z999 68),Z5333,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),(R (R Z6686 u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2760 53),(R (R Z7702 u31 31) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4158 u86 86) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,Z5401,Z1087,Z1087⟩,⟨Z1977,Z6798,Z1977,Z1977⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7788 u31 31) u47 47),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z228,(R Z4390 u109 109),Z228,Z228⟩,⟨Z1312,(R Z5565 u109 109),Z1312,Z1312⟩,⟨(R u121 Z2125 121),Z7071,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z540 u79 79),(R Z4626 u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1479,(R Z5819 u109 109),Z1479,Z1479⟩,⟨(R (R Z2451 u79 79) u109 109),Z7295,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3425⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5108 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1789,(R (R Z6348 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u124 Z2697 124),Z7523,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4260,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1164 87),Z5430,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2024,(R (R Z6868 u64 64) u128 128),Z2024,Z2024⟩,⟨Z2898,(R (R Z7842 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z335 4),(R Z4481 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,Z5674,Z1336,Z1336⟩,⟨(R Z2210 u47 47),(R (R Z7127 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z577 68),Z4652,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1515 32),Z5845,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7389 u47 47),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3527⟩,⟨⟨Z899,(R Z5146 u86 86),Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z6498 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4306,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1202 32),Z5493,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2050,Z6925,Z2050,Z2050⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z373 68),Z4506,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1378,Z5697,Z1378,Z1378⟩,⟨(R Z2240 u123 123),Z7180,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3257⟩,⟨⟨(R u78 Z633 78),Z4692,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6022,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2585,(R (R Z7443 u64 64) u128 128),Z2585,Z2585⟩,Z3591⟩,⟨⟨Z967,(R Z5182 u86 86),Z967,Z967⟩,⟨(R u53 Z1874 53),(R (R Z6590 u31 31) u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R Z7658 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩⟩,⟨⟨⟨Z175,Z4346,Z175,Z175⟩,⟨(R u121 Z1271 121),Z5530,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R (R Z7000 u64 64) u128 128),Z2072,Z2072⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u65 Z430 65),Z4546,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1424 124),Z5748,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2350 46),(R Z7239 u31 31),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3359⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4730,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u42 Z1726 42),Z6150,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2649,(R (R Z7482 u64 64) u128 128),Z2649,Z2649⟩,Z3684⟩,⟨⟨(R u68 Z1008 68),Z5354,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R Z6710 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4170 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1097,Z5407,Z1097,Z1097⟩,⟨(R Z2003 u47 47),Z6819,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2846 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4400,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1316,Z5571,Z1316,Z1316⟩,⟨(R u46 (R u42 Z2143 42) 46),Z7077,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z545 u79 79),(R Z4632 u109 109),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1487,(R Z5824 u109 109),Z1487,Z1487⟩,⟨(R u46 Z2465 46),(R Z7304 u47 47),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3463⟩,⟨⟨(R u65 Z843 65),(R Z5127 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6394,Z1802,Z1802⟩,⟨(R u124 Z2703 124),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4272,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1172 87),Z5450,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2028,Z6887,Z2028,Z2028⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z345 4),Z4485,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1340,(R Z5682 u109 109),Z1340,Z1340⟩,⟨Z2217,(R Z7137 u31 31),Z2217,Z2217⟩,(R u46 Z3178 46)⟩,⟨⟨(R u68 Z586 68),Z4668,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1536 78),Z5852,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7401,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3534⟩,⟨⟨Z914,(R Z5163 u86 86),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z6534 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4314,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5498,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2058,Z6934,Z2058,Z2058⟩,(R u121 Z2932 121)⟩,⟨⟨Z384,Z4510,Z384,Z384⟩,⟨(R Z1389 u123 123),Z5704,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u42 Z2244 42),(R (R Z7187 u64 64) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3317⟩,⟨⟨(R u78 Z681 78),Z4702,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6038,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2602,(R (R Z7458 u31 31) u47 47),Z2602,Z2602⟩,Z3596⟩,⟨⟨(R u4 Z978 4),(R Z5188 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1887 53),(R (R Z6626 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2752 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4356,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),Z5536,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R (R Z7021 u64 64) u128 128),Z2078,Z2078⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u42 Z456 42),(R Z4592 u109 109),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u124 Z1436 124),(R Z5792 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2356 46),Z7251,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3376⟩,⟨⟨(R u15 Z710 15),(R Z5077 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨(R Z2663 u123 123),Z7493,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3696⟩,⟨⟨(R u68 Z1015 68),Z5359,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R (R Z6730 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R (R (R Z7740 u31 31) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4181 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5414,Z1102,Z1102⟩,⟨Z2008,(R (R Z6828 u64 64) u128 128),Z2008,Z2008⟩,⟨Z2878,(R (R (R Z7816 u47 47) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4408,Z281,Z281⟩,⟨Z1322,Z5583,Z1322,Z1322⟩,⟨(R u46 (R u42 Z2149 42) 46),Z7084,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u4 Z555 4),(R Z4641 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,(R Z5830 u109 109),Z1500,Z1500⟩,⟨(R (R Z2479 u47 47) u64 64),Z7343,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3488⟩,⟨⟨Z864,(R Z5133 u86 86),Z864,Z864⟩,⟨Z1814,Z6412,Z1814,Z1814⟩,⟨(R u124 Z2710 124),(R (R Z7551 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4288,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1178 87),Z5475,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2033,Z6909,Z2033,Z2033⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z352 4),Z4490,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1364 u31 31),Z5687,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2224,(R (R Z7151 u64 64) u128 128),Z2224,Z2224⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u68 Z592 68),Z4676,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1592,Z5859,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7422 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3568⟩,⟨⟨(R Z938 u23 23),(R (R Z5168 u86 86) u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1854 68),Z6546,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z7641,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4326,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),Z5508,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2062,Z6940,Z2062,Z2062⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z398 1),(R Z4522 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1393 u123 123),(R Z5728 u109 109),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u124 Z2274 124),Z7194,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3337⟩,⟨⟨(R u78 Z689 78),Z4713,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),Z6078,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z7466,Z2611,Z2611⟩,Z3619⟩,⟨⟨(R u4 Z986 4),Z5325,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R (R Z6652 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R Z7694 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4365,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1290,Z5552,Z1290,Z1290⟩,⟨Z2082,(R Z7034 u47 47),Z2082,Z2082⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z490 u106 106),Z4608,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1470 u31 31),Z5801,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R (R Z7271 u64 64) u128 128),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,Z3384⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5087 u86 86),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),Z6234,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,(R Z7509 u47 47),Z2669,Z2669⟩,Z3721⟩,⟨⟨(R u53 Z1030 53),Z5388,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1966,(R (R Z6763 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4134 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4148 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5396 u109 109),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1974 u110 110),Z6787,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2833 117),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4380,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,(R Z5561 u109 109),Z1305,Z1305⟩,⟨(R u57 Z2100 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3012 57)⟩,⟨⟨Z517,(R Z4622 u109 109),Z517,Z517⟩,⟨Z1475,Z5816,Z1475,Z1475⟩,⟨(R Z2448 u109 109),(R (R Z7286 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3417⟩,⟨⟨(R u32 Z777 32),(R Z5101 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1782,Z6326,Z1782,Z1782⟩,⟨Z2679,Z7520,Z2679,Z2679⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4188 u86 86),Z35,Z35⟩,⟨(R u87 Z1161 87),Z5424,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2018,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2891,(R Z7834 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u87 Z323 87),Z4418,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1330,Z5661,Z1330,Z1330⟩,⟨(R u42 Z2160 42),(R (R Z7094 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z564 4),(R Z4646 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z5839,Z1509,Z1509⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z7376 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3498⟩,⟨⟨Z889,(R Z5141 u86 86),Z889,Z889⟩,⟨(R u4 Z1825 4),(R (R Z6490 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z7576,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4298,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1193 32),(R Z5487 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2044,Z6920,Z2044,Z2044⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z367 68),Z4497,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1372,Z5693,Z1372,Z1372⟩,⟨(R Z2236 u123 123),Z7176,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨Z618,Z4687,Z618,Z618⟩,⟨(R u32 Z1618 32),Z5871,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2582,(R Z7435 u31 31),Z2582,Z2582⟩,Z3585⟩,⟨⟨(R u87 Z956 87),(R Z5176 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1863 68),(R (R Z6566 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4340 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),Z5526,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2068,(R (R Z6981 u64 64) u128 128),Z2068,Z2068⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u65 Z424 65),Z4536,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1405 32),Z5737,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2290 u106 106),Z7220,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3353⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4719,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨Z2634,Z7477,Z2634,Z2634⟩,Z3651⟩,⟨⟨(R u68 Z1002 68),Z5334,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R (R Z6688 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R Z7703 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4160 u86 86) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z5402,Z1088,Z1088⟩,⟨Z1984,(R Z6803 u47 47),Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4392 u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1313,Z5566,Z1313,Z1313⟩,⟨(R (R Z2131 u106 106) u109 109),Z7072,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z541 u79 79),(R Z4628 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1481,(R Z5821 u109 109),Z1481,Z1481⟩,⟨(R Z2452 u79 79),(R Z7298 u31 31),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3427⟩,⟨⟨(R u1 Z814 1),(R Z5109 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z6358,Z1796,Z1796⟩,⟨Z2698,(R Z7528 u47 47),Z2698,Z2698⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4266,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1165 87),(R Z5446 u109 109),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2025,(R Z6871 u47 47),Z2025,Z2025⟩,⟨Z2901,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z339 4),(R Z4482 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1337,Z5678,Z1337,Z1337⟩,⟨(R Z2212 u47 47),(R Z7128 u31 31),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z580 68),Z4656,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z5846,Z1518,Z1518⟩,⟨(R Z2505 u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3528⟩,⟨⟨Z905,(R (R Z5157 u86 86) u109 109),Z905,Z905⟩,⟨(R u4 Z1833 4),(R Z6521 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4308,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1205 u23 23),Z5494,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2052,Z6926,Z2052,Z2052⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z377 68),Z4507,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,Z5700,Z1379,Z1379⟩,⟨(R Z2241 u123 123),Z7181,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4694,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z6026 u64 64) u128 128),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2598,(R Z7450 u47 47),Z2598,Z2598⟩,Z3593⟩,⟨⟨Z970,(R Z5183 u86 86),Z970,Z970⟩,⟨(R u53 Z1879 53),(R (R Z6592 u31 31) u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4350,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),Z5531,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,(R (R Z7006 u31 31) u47 47),Z2073,Z2073⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z431 65),Z4548,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1429 124),Z5752,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2351 46),Z7243,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3372⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4732,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u42 Z1729 42),(R (R Z6166 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2658,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2658,Z2658⟩,Z3686⟩,⟨⟨(R u68 Z1010 68),(R Z5355 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1939 46),(R (R Z6712 u64 64) u128 128),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2781 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4172 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z5410,Z1098,Z1098⟩,⟨Z2004,(R Z6820 u31 31),Z2004,Z2004⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7805 u47 47),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4402,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1317,Z5575,Z1317,Z1317⟩,⟨(R u42 Z2145 42),(R (R Z7081 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z4633 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R Z5826 u109 109),Z1495,Z1495⟩,⟨(R u46 Z2467 46),(R (R Z7306 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3465⟩,⟨⟨(R u65 Z845 65),(R Z5129 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R (R Z6398 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u124 Z2706 124),Z7539,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4280,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1175 87),Z5452,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2029,(R (R Z6900 u64 64) u128 128),Z2029,Z2029⟩,Z2908⟩,⟨⟨(R u4 Z346 4),Z4487,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1341,(R Z5683 u109 109),Z1341,Z1341⟩,⟨Z2219,(R Z7140 u31 31),Z2219,Z2219⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z587 68),Z4670,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1545 78),Z5855,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7402 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3550⟩,⟨⟨(R Z915 u86 86),(R (R Z5165 u86 86) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),Z6538,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4316,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z5502,Z1235,Z1235⟩,⟨Z2059,Z6936,Z2059,Z2059⟩,(R u121 Z2933 121)⟩,⟨⟨Z387,Z4511,Z387,Z387⟩,⟨(R Z1390 u123 123),Z5707,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u42 Z2246 42),Z7190,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3319⟩,⟨⟨(R u78 Z683 78),Z4704,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨Z2607,(R (R (R Z7460 u31 31) u64 64) u128 128),Z2607,Z2607⟩,Z3613⟩,⟨⟨(R u4 Z980 4),(R Z5189 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),(R (R Z6628 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,(R (R Z7681 u64 64) u128 128),Z2753,Z2753⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4361,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),Z5538,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,(R (R Z7026 u64 64) u128 128),Z2079,Z2079⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R Z461 u14 14),Z4598,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1441 u96 96),(R Z5794 u109 109),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 (R u42 Z2359 42) 46),(R (R Z7256 u64 64) u128 128),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,Z3378⟩,⟨⟨(R u15 Z716 15),(R (R Z5080 u86 86) u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1750,Z6194,Z1750,Z1750⟩,⟨(R Z2665 u123 123),Z7499,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3713⟩,⟨⟨(R u68 Z1016 68),Z5361,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6734,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z7745 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4182 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1156 87),Z5417,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2010,Z6829,Z2010,Z2010⟩,⟨(R Z2880 u64 64),(R (R Z7817 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z290 15),Z4413,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1325,Z5586,Z1325,Z1325⟩,⟨(R u42 Z2151 42),(R Z7086 u31 31),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z557 4),(R Z4642 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1501 32),(R Z5831 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2485,(R Z7344 u31 31),Z2485,Z2485⟩,Z3489⟩,⟨⟨Z879,(R Z5134 u86 86),Z879,Z879⟩,⟨Z1815,(R (R Z6446 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2715,(R (R Z7556 u64 64) u128 128),Z2715,Z2715⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4290,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1179 87),(R Z5481 u109 109),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2034,Z6910,Z2034,Z2034⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z353 4),Z4491,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1367 u31 31),Z5688,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2226,(R (R Z7157 u64 64) u128 128),Z2226,Z2226⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨(R u87 Z1594 87),Z5862,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7428,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩,⟨⟨(R Z942 u23 23),(R (R Z5170 u86 86) u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1857 68),Z6550,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4328,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1250 57),Z5521,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2064,(R Z6943 u47 47),Z2064,Z2064⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z415 65),(R Z4524 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z5730 u109 109),Z1394,Z1394⟩,⟨(R u124 Z2276 124),Z7196,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3339⟩,⟨⟨(R u78 Z690 78),Z4714,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1694 65),(R Z6090 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z7467 u64 64) u128 128),Z2613,Z2613⟩,Z3620⟩,⟨⟨(R u4 Z987 4),Z5328,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R Z6662 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z7695,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4366,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1291,Z5555,Z1291,Z1291⟩,⟨Z2083,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2979 121)⟩,⟨⟨Z493,Z4613,Z493,Z493⟩,⟨(R Z1471 u31 31),Z5805,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2432,(R Z7275 u47 47),Z2432,Z2432⟩,Z3385⟩,⟨⟨Z758,(R Z5090 u86 86),Z758,Z758⟩,⟨(R Z1763 u106 106),Z6270,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,(R (R Z7511 u64 64) u128 128),Z2670,Z2670⟩,Z3722⟩,⟨⟨(R u53 Z1032 53),(R Z5390 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1969,Z6779,Z1969,Z1969⟩,⟨(R u53 Z2809 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4136 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z5397,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),(R (R Z6792 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2834 117),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4388,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,(R Z5562 u109 109),Z1310,Z1310⟩,⟨(R u57 Z2102 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3013 57)⟩,⟨⟨Z529,(R Z4624 u109 109),Z529,Z529⟩,⟨Z1476,(R Z5817 u109 109),Z1476,Z1476⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3422⟩,⟨⟨(R u78 Z797 78),(R Z5103 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1787,Z6342,Z1787,Z1787⟩,⟨Z2689,(R (R Z7521 u64 64) u128 128),Z2689,Z2689⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4254,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1162 87),Z5425,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2021,(R Z6860 u47 47),Z2021,Z2021⟩,⟨Z2895,(R (R Z7836 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z329 u79 79),Z4472,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1331,(R Z5672 u109 109),Z1331,Z1331⟩,⟨Z2189,(R Z7109 u31 31),Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z4648 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1511 32),Z5841,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2502 u110 110),(R (R Z7382 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3501⟩,⟨⟨Z890,(R Z5142 u86 86),Z890,Z890⟩,⟨(R u4 Z1827 4),(R (R Z6492 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4300,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1196 32),Z5488,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2045,(R Z6923 u31 31),Z2045,Z2045⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z371 68),Z4498,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1373,Z5694,Z1373,Z1373⟩,⟨(R Z2238 u123 123),Z7178,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨Z619,Z4688,Z619,Z619⟩,⟨(R u32 Z1620 32),Z5990,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2583,Z7439,Z2583,Z2583⟩,Z3586⟩,⟨⟨Z958,(R Z5177 u86 86),Z958,Z958⟩,⟨(R u68 Z1864 68),(R (R Z6567 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z7654 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4342,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z5527,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,(R Z6983 u31 31),Z2070,Z2070⟩,Z2946⟩,⟨⟨(R u65 Z427 65),Z4540,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1406 32),Z5741,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2321 u47 47),(R (R Z7226 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3355⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4720,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨Z2635,(R (R Z7478 u64 64) u128 128),Z2635,Z2635⟩,Z3682⟩,⟨⟨(R u68 Z1004 68),Z5338,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1928,Z1928⟩,⟨(R u53 Z2762 53),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4162 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,Z5403,Z1090,Z1090⟩,⟨(R Z1998 u47 47),(R (R Z6805 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2844 117),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4394,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1314,Z5568,Z1314,Z1314⟩,⟨(R u42 Z2138 42),Z7074,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u124 Z3093 124)⟩,⟨⟨Z543,(R Z4629 u109 109),Z543,Z543⟩,⟨Z1484,(R Z5822 u109 109),Z1484,Z1484⟩,⟨(R (R Z2453 u79 79) u109 109),Z7299,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3460⟩,⟨⟨Z833,(R Z5113 u86 86),Z833,Z833⟩,⟨Z1797,Z6362,Z1797,Z1797⟩,⟨(R u124 Z2700 124),(R (R Z7530 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4267,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1166 87),Z5447,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2026,(R (R Z6873 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2904,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),(R Z4483 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R Z5680 u109 109),Z1338,Z1338⟩,⟨(R Z2215 u47 47),(R Z7134 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3158⟩,⟨⟨(R u68 Z581 68),Z4660,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1532 78),Z5848,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3530⟩,⟨⟨(R Z911 u86 86),(R Z5158 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),(R (R Z6530 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R (R Z7602 u31 31) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4310,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1215 87),Z5495,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2055,(R (R Z6931 u64 64) u128 128),Z2055,Z2055⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z378 68),Z4508,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1381,Z5701,Z1381,Z1381⟩,⟨Z2242,Z7182,Z2242,Z2242⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u78 Z679 78),Z4696,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z6028 u64 64) u128 128),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2599,(R (R Z7452 u64 64) u128 128),Z2599,Z2599⟩,Z3594⟩,⟨⟨(R u4 Z973 4),(R Z5185 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1883 53),(R Z6594 u31 31),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2750 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4352,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),(R Z5534 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2076,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2076,Z2076⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z436,Z4552,Z436,Z436⟩,⟨(R u124 Z1430 124),(R Z5789 u109 109),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z7245 u47 47),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,Z3373⟩,⟨⟨(R u15 Z706 15),(R Z5074 u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1735,(R (R Z6168 u64 64) u128 128),Z1735,Z1735⟩,⟨(R Z2660 u123 123),(R (R Z7488 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3690⟩,⟨⟨(R u68 Z1012 68),Z5356,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1942 46),Z6715,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2782 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4174 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,Z5411,Z1100,Z1100⟩,⟨Z2005,Z6823,Z2005,Z2005⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z7807 u64 64) u128 128),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4404,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1319,Z5579,Z1319,Z1319⟩,⟨(R u46 (R u42 Z2147 42) 46),Z7082,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4634 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1498,(R Z5827 u109 109),Z1498,Z1498⟩,⟨(R u46 Z2469 46),(R (R Z7319 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3467⟩,⟨⟨(R u65 Z851 65),(R (R Z5130 u86 86) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z6400 u64 64) u128 128),Z1808,Z1808⟩,⟨(R u124 Z2707 124),Z7544,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4282 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1176 87),Z5458,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2030,Z6905,Z2030,Z2030⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z347 4),Z4488,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R Z5685 u109 109),Z1349,Z1349⟩,⟨Z2220,(R (R Z7142 u31 31) u47 47),Z2220,Z2220⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u68 Z589 68),Z4672,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5856,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7403,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩,⟨⟨(R Z916 u86 86),(R (R Z5166 u86 86) u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1851 68),Z6542,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4322,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),Z5504,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,(R Z6937 u31 31),Z2060,Z2060⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z389 1),Z4512,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u123 123),(R Z5725 u109 109),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2267 u60 60),Z7191,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3321⟩,⟨⟨(R u78 Z684 78),Z4706,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),Z6050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z7462,Z2608,Z2608⟩,Z3614⟩,⟨⟨(R u4 Z982 4),(R Z5192 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),(R Z6642 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4362,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1282,Z5540,Z1282,Z1282⟩,⟨Z2080,(R Z7028 u47 47),Z2080,Z2080⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u78 Z472 78),Z4600,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,(R Z5795 u109 109),Z1447,Z1447⟩,⟨(R u46 (R u42 Z2360 42) 46),(R (R Z7262 u31 31) u47 47),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,Z3380⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5081 u86 86),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1760 u106 106),(R (R Z6230 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,(R Z7503 u31 31),Z2666,Z2666⟩,Z3718⟩,⟨⟨Z1018,Z5362,Z1018,Z1018⟩,⟨Z1962,(R (R Z6747 u64 64) u128 128),Z1962,Z1962⟩,⟨(R Z2805 u86 86),(R (R Z7747 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4183 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1157 87),Z5419,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2011,(R Z6839 u31 31),Z2011,Z2011⟩,⟨(R Z2881 u64 64),(R (R Z7822 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z304 u23 23),Z4414,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1326,(R Z5655 u109 109),Z1326,Z1326⟩,⟨(R u46 (R u42 Z2153 42) 46),Z7087,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,Z3105⟩,⟨⟨(R u4 Z560 4),(R Z4643 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1502 32),(R Z5833 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2487,(R (R Z7361 u64 64) u128 128),Z2487,Z2487⟩,Z3491⟩,⟨⟨Z882,(R Z5136 u86 86),Z882,Z882⟩,⟨Z1816,(R (R Z6448 u64 64) u128 128),Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7559,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4291,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1180 87),(R Z5482 u109 109),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,Z6911,Z2038,Z2038⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z361 68),Z4492,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1368,Z5689,Z1368,Z1368⟩,⟨Z2228,(R (R Z7162 u64 64) u128 128),Z2228,Z2228⟩,Z3211⟩,⟨⟨(R u15 Z612 15),Z4680,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u87 Z1597 87),Z5864,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,(R Z7431 u47 47),Z2560,Z2560⟩,Z3574⟩,⟨⟨(R u87 Z948 87),(R (R Z5171 u86 86) u109 109),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1859 68),Z6562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z7643 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4334,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1251 57),Z5523,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2065,(R (R Z6945 u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),Z4528,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1395 32),Z5732,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2278 124),Z7197,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3341⟩,⟨⟨(R u78 Z692 78),Z4716,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1698 65),(R (R Z6098 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2621,(R Z7471 u47 47),Z2621,Z2621⟩,Z3635⟩,⟨⟨(R u4 Z989 4),Z5329,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R (R Z6670 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4367,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z5557,Z1299,Z1299⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z499 15),Z4614,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1472,Z5806,Z1472,Z1472⟩,⟨Z2433,(R (R Z7277 u64 64) u128 128),Z2433,Z2433⟩,Z3412⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5094 u86 86) u109 109),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1764 u106 106),(R (R Z6290 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,(R Z7513 u31 31),Z2672,Z2672⟩,Z3727⟩,⟨⟨(R u53 Z1033 53),(R Z5391 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1971 u110 110),Z6781,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2817 53),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4141 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28514 ok28514)
