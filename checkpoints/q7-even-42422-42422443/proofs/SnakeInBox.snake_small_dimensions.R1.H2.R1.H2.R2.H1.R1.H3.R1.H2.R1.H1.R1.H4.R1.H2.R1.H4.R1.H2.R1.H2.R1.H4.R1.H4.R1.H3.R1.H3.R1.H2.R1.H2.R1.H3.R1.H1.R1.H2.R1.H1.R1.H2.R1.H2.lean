import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s13783 : Store4 := (node (node (node (node (node (lf 548869) (lf 16980091061) (lf 8389566565) (lf 15436562534)) (node (lf 81000834017446539126980612) (lf 121510062301325) (lf 3514795) (lf 17181728782)) (node (lf 14765490316) (lf 104576584825608357357895706) (lf 3457381) (lf 1022413883576811558)) (node (lf 26941055082509) (lf 1859755) (lf 139653278367751) (lf 140749836845076))) (node (node (lf 1204359) (lf 8412634141899923931268) (lf 974935) (lf 119861129461846)) (node (lf 3288473613) (lf 12396576851988690042896) (lf 3326223) (lf 124804636295190)) (node (lf 29140078338083) (lf 140202699612319) (lf 3219847) (lf 140752723509296)) (node (lf 1369121227708629008) (lf 16980484269) (lf 12483657772) (lf 1369121227708629008))) (node (node (lf 122887) (lf 5973286983) (lf 9445854497302812360888) (lf 1144040764490956900)) (node (lf 115460667523219) (lf 14832836805) (lf 3309861) (lf 124806918242330)) (node (lf 1384489) (lf 107598678076773038304280612) (lf 125356003598436) (lf 17181728956)) (node (lf 31339638464533) (lf 17248886961) (lf 13825851470) (lf 31339638464533))) (node (node (lf 1384581) (lf 15638077641) (lf 141304224522429) (lf 1044959917515800588)) (node (lf 5972893717) (lf 122609976533143) (lf 3260743) (lf 1022438072430329888)) (node (lf 12416524453) (lf 15638257893) (lf 14362402902) (lf 1022435876628267088)) (node (lf 8120639541) (lf 2007251) (lf 117659824472116) (lf 8120639541)))) (node (node (node (lf 548871) (lf 466977) (lf 2040053) (lf 139653279072356)) (node (lf 112711552835723) (lf 8707854107422429315212) (lf 3260681) (lf 124805307432980)) (node (lf 14899470486) (lf 1126021967331868874) (lf 3457387) (lf 1022425978204897318)) (node (lf 103915460010125) (lf 9224444023323630321834) (lf 1425566) (lf 1153022670414479392))) (node (node (lf 1597579) (lf 98531217785703672605851654) (lf 17114783975) (lf 17047404630)) (node (lf 5436219409) (lf 14027448525) (lf 3277077) (lf 124807187447830)) (node (lf 99517413499043) (lf 140202699514015) (lf 3473789) (lf 1022425979412856888)) (node (lf 11879686313) (lf 2089199) (lf 117659287601196) (lf 11879686313))) (node (node (lf 1237127) (lf 7047028805) (lf 1024123) (lf 1022399588180606988)) (node (lf 1243022085866012676) (lf 134154915823812) (lf 3309873) (lf 124808529051674)) (node (lf 7046766631) (lf 9003074085041039229092) (lf 17047076997) (lf 1022435875822960708)) (node (lf 103916265447589) (lf 1153052362330144944) (lf 15302246500) (lf 103916265447589))) (node (node (lf 1384601) (lf 13758980291) (lf 141304358953199) (lf 124804636262414)) (node (lf 12416393367) (lf 9076798001593970114710) (lf 3244369) (lf 140754333990944)) (node (lf 15637881001) (lf 16712016041) (lf 15301927012) (lf 140754334384208)) (node (lf 136351858458776) (lf 2023635) (lf 125356405981236) (lf 136351858458776)))) (node (node (node (lf 548883) (lf 4765294659) (lf 2007269) (lf 17047322700)) (node (lf 1215980696489771014) (lf 52232238784527) (lf 3244301) (lf 15235252244)) (node (lf 88521290481808) (lf 1810651) (lf 3424627) (lf 140752723427366)) (node (lf 8707709974640019669132) (lf 8389500973) (lf 1523870) (lf 140750106165284))) (node (node (lf 106501) (lf 7896134315035445444742) (lf 13872496543863466164280) (lf 138553095848026)) (node (lf 11879587985) (lf 6107586627) (lf 3162395) (lf 1022435872735952918)) (node (lf 8412490009117514285188) (lf 843875) (lf 1089543) (lf 140752723574840)) (node (lf 434227) (lf 16040911055) (lf 138550008840236) (lf 434227))) (node (node (lf 598041) (lf 13490512069) (lf 2056411) (lf 1022408384273760268)) (node (lf 963853893275631750) (lf 52232775721031) (lf 3359031) (lf 17181728794)) (node (lf 3825606697) (lf 9076870068535266394310) (lf 139650057412660) (lf 140754334285892)) (node (lf 1098981675319574692) (lf 1153051262549885104) (lf 2080942) (lf 1098981675319574692))) (node (node (lf 1138699) (lf 14698504387) (lf 1153061709118619870) (lf 124805710135310)) (node (lf 14564139161) (lf 12691900403601495359512) (lf 3227993) (lf 124807187562532)) (node (lf 12550774955) (lf 1958125) (lf 16644104312) (lf 140754334482524)) (node (lf 137451571470514) (lf 1859795) (lf 1144039661758087220) (lf 137451571470514)))) (node (node (node (lf 1204357) (lf 11953832472922519257092) (lf 8121147479) (lf 138552290541646)) (node (lf 2214731791) (lf 1071971074416656582) (lf 3211535) (lf 124809065988116)) (node (lf 12013838499) (lf 16980353229) (lf 3408249) (lf 1022424879364341808)) (node (lf 130853696299178) (lf 1941677) (lf 11678351404) (lf 1153042463234687032))) (node (node (lf 1155205) (lf 8486466157489704943750) (lf 141303956185273) (lf 17047535718)) (node (lf 1543675923) (lf 1728707) (lf 3244321) (lf 140754333909014)) (node (lf 10847144904496058220550) (lf 1859747) (lf 139649520541740) (lf 124808529936464)) (node (lf 12148170899) (lf 15906709681) (lf 1523886) (lf 12148170899))) (node (node (lf 1384583) (lf 14027399365) (lf 1711436586065756268) (lf 1022424876948422668)) (node (lf 2214797335) (lf 103367511432038939215151174) (lf 3227973) (lf 1022424878290599968)) (node (lf 11879653543) (lf 66527500755045) (lf 13691297868) (lf 1022439174492110918)) (node (lf 1515577) (lf 111830139851395718072385586) (lf 8412634130898297126964) (lf 1515577))) (node (node (lf 2885902347) (lf 44535388872717) (lf 17249050873) (lf 124807723646990)) (node (lf 14832607393) (lf 16711885001) (lf 3440987) (lf 1022435873675477028)) (node (lf 12550758563) (lf 2056431) (lf 2080903) (lf 6789194529629104635916)) (node (lf 12685107381) (lf 2007157) (lf 13825949774) (lf 12685107381))))) (node (node (node (node (lf 90119) (lf 16980091053) (lf 8389566517) (lf 16644522104)) (node (lf 9887797121270329483268) (lf 121509793800333) (lf 3547567) (lf 17181925390)) (node (lf 122606352326807) (lf 104576584816600607743361050) (lf 3457383) (lf 1022418281623388198)) (node (lf 11068532859376786292748) (lf 2056395) (lf 139653278654564) (lf 17181409300))) (node (node (lf 1335431) (lf 1630279) (lf 17114800375) (lf 125358687682646)) (node (lf 5435957261) (lf 12396576851988690042896) (lf 3178773) (lf 1022405086409916438)) (node (lf 55528894308389) (lf 140202699579599) (lf 3375485) (lf 140754334122032)) (node (lf 11879702701) (lf 15906480301) (lf 139650460385324) (lf 11879702701))) (node (node (lf 188423) (lf 7047028807) (lf 9445854497302812229816) (lf 124805308178464)) (node (lf 10182836929063844724740) (lf 1098999269854691524) (lf 3211559) (lf 15235252250)) (node (lf 2751782949) (lf 107598678076771388835266596) (lf 126455515226214) (lf 17181925564)) (node (lf 11363716797751741530148) (lf 15638077617) (lf 1035941175670653006) (lf 11363716797751741530148))) (node (node (lf 1646725) (lf 15638143177) (lf 9445872513900345131228) (lf 140752723214348)) (node (lf 3825475609) (lf 9076798002144061571270) (lf 3342663) (lf 1022439171941974048)) (node (lf 15637749925) (lf 16712016103) (lf 14630821978) (lf 1022439175163199568)) (node (lf 136901614280857) (lf 2007219) (lf 9150548929844295155764) (lf 136901614280857)))) (node (node (node (lf 155659) (lf 401441) (lf 16712114357) (lf 117661435084876)) (node (lf 11611021453) (lf 1695823) (lf 3293449) (lf 124805710135316)) (node (lf 1318945) (lf 1810525) (lf 3285391) (lf 1022431475763118118)) (node (lf 8707709976289488486564) (lf 8389501029) (lf 12080889908) (lf 6789149506826970382372))) (node (node (lf 1597603) (lf 98531217821732469624815622) (lf 17114783959) (lf 1144039664039788630)) (node (lf 10805715085) (lf 14027432081) (lf 3293461) (lf 1022424877619511318)) (node (lf 125905692565667) (lf 1144036915530088654) (lf 3506557) (lf 1022431476971077688)) (node (lf 11879686289) (lf 1958095) (lf 1144031964639707180) (lf 11879686289))) (node (node (lf 1368199) (lf 5973352521) (lf 1007707) (lf 124803965206540)) (node (lf 1243022086067363844) (lf 134155184259268) (lf 3424565) (lf 124809065988122)) (node (lf 3288670245) (lf 9003074083391570215076) (lf 1026919677798285319) (lf 1022439174357893188)) (node (lf 9002857885867424759972) (lf 1071986469257216176) (lf 15436464230) (lf 9002857885867424759972))) (node (node (lf 1646745) (lf 13758980235) (lf 141304358953183) (lf 15233925134)) (node (lf 14563877015) (lf 1777753) (lf 3342673) (lf 1022408385884373028)) (node (lf 1400875) (lf 9150634525732254580904) (lf 15436128358) (lf 1022439175700070488)) (node (lf 136351858360472) (lf 2023603) (lf 136351522422836) (lf 136351858360472)))) (node (node (node (lf 548899) (lf 13356277955) (lf 16443547829) (lf 9150611993433217990732)) (node (lf 9961593089371192508422) (lf 52232104501263) (lf 3260685) (lf 124807723646996)) (node (lf 2617548835) (lf 16980353229) (lf 3539315) (lf 140754334040102)) (node (lf 96768768688294) (lf 1941733) (lf 15302115428) (lf 140750106329144))) (node (node (lf 172037) (lf 8486430125394151096454) (lf 13872496543863466033208) (lf 17047437402)) (node (lf 14027071633) (lf 6107586579) (lf 3277083) (lf 1022439171270885398)) (node (lf 8412526037914533249156) (lf 1876195) (lf 1294469) (lf 140754334187576)) (node (lf 3557187603) (lf 17114718415) (lf 17047060524) (lf 3557187603))) (node (node (lf 79791760605869320014184452) (lf 14027399367) (lf 2056379) (lf 1022413881831981068)) (node (lf 963857191877664902) (lf 52232775720983) (lf 3350935) (lf 1022408385615937568)) (node (lf 7046832169) (lf 9076870068535266394278) (lf 1523847) (lf 1022431477910601798)) (node (lf 466983) (lf 958563) (lf 12483723316) (lf 466983))) (node (node (lf 1006739467) (lf 14698504331) (lf 1148555360443678942) (lf 124806381305870)) (node (lf 155032951603210) (lf 1549304248486395928) (lf 3277145) (lf 1022424878559035428)) (node (lf 11611234443) (lf 1941731) (lf 16912523388) (lf 140754334498910)) (node (lf 137451571470506) (lf 1859763) (lf 9298276004821570879540) (lf 137451571470506)))) (node (node (node (lf 1335429) (lf 15369543875) (lf 991351) (lf 17047339086)) (node (lf 3288473615) (lf 1071978771065200842) (lf 3244303) (lf 124809468690452)) (node (lf 12013854883) (lf 1826911) (lf 3424633) (lf 1022425978875985968)) (node (lf 130853696299174) (lf 15906676941) (lf 7527082324569524437036) (lf 130853696299174))) (node (node (lf 1351813) (lf 1646665) (lf 141303956054201) (lf 138555109113976)) (node (lf 1812111379) (lf 1728659) (lf 3277089) (lf 124805307432986)) (node (lf 783718705347707014) (lf 1876069) (lf 98967724531764) (lf 124809066807384)) (node (lf 12550824099) (lf 17248919729) (lf 17047175342) (lf 12550824099))) (node (node (lf 1646727) (lf 14564270277) (lf 1711436586065756252) (lf 1022425976460066828)) (node (lf 5972893719) (lf 122610110881991) (lf 3342661) (lf 1022425977802244128)) (node (lf 12416524455) (lf 66527500738633) (lf 963883579015348302) (lf 1044959921408114758)) (node (lf 466997) (lf 2023669) (lf 1144026467618357300) (lf 466997))) (node (node (lf 111062084059275) (lf 100344827939109294114947140) (lf 141304291885304) (lf 124807857881102)) (node (lf 14832607373) (lf 16711884953) (lf 3490139) (lf 1044959919126413348)) (node (lf 12550758539) (lf 1958091) (lf 1035953267681312868) (lf 1153022669072302092)) (node (lf 12685107373) (lf 8389599349) (lf 14362820694) (lf 12685107373))))) (node (node (node (node (lf 155655) (lf 1135011022429913260) (lf 7852564533) (lf 16912957564)) (node (lf 11610988683) (lf 8707800064226900869260) (lf 3211529) (lf 124804636262420)) (node (lf 122056529404054) (lf 1126021967399051474) (lf 3211625) (lf 124807187578918)) (node (lf 103915728511141) (lf 2056363) (lf 139653412872294) (lf 140749836845082))) (node (node (lf 1204363) (lf 56630687948871) (lf 16712130791) (lf 136353804124246)) (node (lf 3288604689) (lf 1513254010252492816) (lf 3195157) (lf 1022407285433204758)) (node (lf 55528894341157) (lf 122609976598687) (lf 3391869) (lf 124807187726392)) (node (lf 11879702697) (lf 7449927759) (lf 1144026467081486380) (lf 11879702697))) (node (node (lf 319495) (lf 5436416069) (lf 9187586568371679461560) (lf 124803965108236)) (node (lf 1243006692703223812) (lf 120960776290500) (lf 3309863) (lf 124807723647002)) (node (lf 3288670247) (lf 128108474179749) (lf 136351119876216) (lf 1022425980218163268)) (node (lf 11363716797751741530132) (lf 17248690353) (lf 14362722390) (lf 11363716797751741530132))) (node (node (lf 1253521) (lf 6107537483) (lf 9445872513900345131196) (lf 140754333827084)) (node (lf 5972959257) (lf 9076798002144061571222) (lf 3457357) (lf 1044959918857977888)) (node (lf 12416589993) (lf 16712016101) (lf 15301640197) (lf 1044959922079203408)) (node (lf 101716906541208) (lf 2056439) (lf 1144031965176578100) (lf 101716906541208)))) (node (node (node (lf 286731) (lf 3825606689) (lf 2072821) (lf 125358016593996)) (node (lf 13758734477) (lf 52232238784583) (lf 3326217) (lf 124806381305876)) (node (lf 158331889188880) (lf 68725718605901) (lf 3482023) (lf 1022435873809694758)) (node (lf 8707655931444491223180) (lf 7315693613) (lf 1116991674238566452) (lf 7305739405685070168100))) (node (node (lf 7158066364012550996100) (lf 127007486189767) (lf 2039929) (lf 125358956118106)) (node (lf 11879456909) (lf 941365585509941392) (lf 3211543) (lf 1022425977131155478)) (node (lf 99517413531813) (lf 1004422578034032798) (lf 3539325) (lf 1022435875017654328)) (node (lf 797232803100295312) (lf 1958063) (lf 119858310889516) (lf 797232803100295312))) (node (node (lf 1630343) (lf 7047094345) (lf 2072827) (lf 1022405085738827788)) (node (lf 10256777027746147745798) (lf 134155184308420) (lf 3473717) (lf 124809468690458)) (node (lf 3825541157) (lf 57731273252903) (lf 1026919680147488820) (lf 1044959921273897028)) (node (lf 1098981675520925874) (lf 1153052362329948336) (lf 16644423800) (lf 1098981675520925874))) (node (node (lf 1646761) (lf 13893198019) (lf 9445881521099734106334) (lf 124805307432974)) (node (lf 12416458905) (lf 66526426882073) (lf 3424599) (lf 1022413883442593828)) (node (lf 11745468587) (lf 893027) (lf 15436144742) (lf 1044959922616074328)) (node (lf 1116994424494424216) (lf 2056419) (lf 138550545711156) (lf 1116994424494424216)))) (node (node (node (lf 77978150488493595035746308) (lf 14161600707) (lf 2007221) (lf 1144039663368699980)) (node (lf 1216014781350232070) (lf 122609573945543) (lf 3326221) (lf 124807857881108)) (node (lf 11208532131) (lf 1810637) (lf 3252619) (lf 1022418282294476848)) (node (lf 1071953480082866342) (lf 2072813) (lf 16644292728) (lf 7969885253729721565240))) (node (node (lf 303109) (lf 8486466154191170060422) (lf 13872496542763149099064) (lf 138553766936676)) (node (lf 14027202705) (lf 1761491) (lf 3178785) (lf 1044959918186889238)) (node (lf 8412526040113556504708) (lf 1892579) (lf 95669055430700) (lf 124807724630084)) (node (lf 12550840499) (lf 17114718383) (lf 9298276000423524368428) (lf 12550840499))) (node (node (lf 1187975) (lf 14564270279) (lf 2072701) (lf 1022418279878557708)) (node (lf 1253401) (lf 48934106488855) (lf 3522881) (lf 1022418281220735008)) (node (lf 7046897705) (lf 9076870067985174806694) (lf 126456320548966) (lf 1022435875957178438)) (node (lf 3825524759) (lf 974931) (lf 139650460450868) (lf 3825524759))) (node (node (lf 1812045835) (lf 1679437) (lf 17249067261) (lf 124806918242318)) (node (lf 12684894349) (lf 16711885015) (lf 3293529) (lf 1022425978070679588)) (node (lf 12550791339) (lf 1941675) (lf 2080773) (lf 140753059471464)) (node (lf 1126003273486450858) (lf 1728691) (lf 1144050656874528820) (lf 1126003273486450858)))) (node (node (node (lf 1597573) (lf 13758963909) (lf 7986798679) (lf 8486529207877977800782)) (node (lf 5435957263) (lf 1071978770998051014) (lf 3260687) (lf 127558583386132)) (node (lf 8338730055520019054755) (lf 52232909938767) (lf 3449251) (lf 1022431476434206768)) (node (lf 130853629149350) (lf 15906676909) (lf 98967589650476) (lf 130853629149350))) (node (node (lf 1613957) (lf 4899528773) (lf 136904835801273) (lf 17047683192)) (node (lf 3422724115) (lf 14698569923) (lf 3326241) (lf 124805575901210)) (node (lf 8486285992611741450374) (lf 57731139018789) (lf 12483674245) (lf 124809335242844)) (node (lf 12550824083) (lf 15906513073) (lf 13691633740) (lf 12550824083))) (node (node (lf 1187973) (lf 15638012101) (lf 1711436586065690716) (lf 1022431474018287628)) (node (lf 2214797333) (lf 122610110881943) (lf 3211591) (lf 1022431475360464928)) (node (lf 15637749927) (lf 13282128667113555558440) (lf 13825515598) (lf 140752723689542)) (node (lf 8120639541) (lf 2056437) (lf 113261777895476) (lf 8120639541))) (node (node (lf 9887652990688889487364) (lf 121510062301381) (lf 3260675) (lf 124808529051662)) (node (lf 12617777292) (lf 1117012018962432152) (lf 3318163) (lf 140752723410980)) (node (lf 6862972516324592599178) (lf 1958059) (lf 139653278367749) (lf 828750296124751886)) (node (lf 16980091067) (lf 8121131109) (lf 14631256154) (lf 16980091067))))) (node (node (node (node (lf 286727) (lf 466993) (lf 16712114405) (lf 2080954)) (node (lf 13758472331) (lf 8707854109071898132620) (lf 3227913) (lf 15233925140)) (node (lf 14899478687) (lf 1126020867820241098) (lf 3309929) (lf 1022424878693253158)) (node (lf 97318390243469) (lf 1663147) (lf 11544018988) (lf 7674674284960909033504))) (node (node (lf 1335435) (lf 98530627489893313900199942) (lf 16712130775) (lf 138552827412566)) (node (lf 5436088337) (lf 1513254010118275088) (lf 3227925) (lf 1022408384944848918)) (node (lf 88253503491431971867082756) (lf 140202699579551) (lf 3441021) (lf 1022424879901212728)) (node (lf 11879702673) (lf 1958119) (lf 113261241024556) (lf 11879702673))) (node (node (lf 581639) (lf 5973286981) (lf 2056315) (lf 124803965157388)) (node (lf 10182836929063844724740) (lf 134155184308434) (lf 3457325) (lf 124807857881114)) (node (lf 3825541159) (lf 9003074085041039229124) (lf 138550143131772) (lf 1022431477776384068)) (node (lf 11363716797751741415444) (lf 1153052362330144976) (lf 14631157850) (lf 11363716797751741415444))) (node (node (lf 1646737) (lf 6107553867) (lf 9335178535360133824700) (lf 15233875982)) (node (lf 10805780631) (lf 9076770979996205891734) (lf 3178833) (lf 140752723378208)) (node (lf 15637815465) (lf 16712016073) (lf 15301910628) (lf 140752723771472)) (node (lf 136351858458792) (lf 2023651) (lf 119858847760436) (lf 136351858458792)))) (node (node (node (lf 548875) (lf 175925618933792) (lf 16980549813) (lf 136353133035596)) (node (lf 7527046280383705464964) (lf 44535523106831) (lf 3195149) (lf 124806918242324)) (node (lf 10805829785) (lf 14832853197) (lf 3359091) (lf 1044959919260631078)) (node (lf 8707709976289488486540) (lf 8389501005) (lf 139650057617460) (lf 1153022670682914852))) (node (node (lf 1089541) (lf 127007486173379) (lf 66527500640313) (lf 136354072559706)) (node (lf 14026940557) (lf 6107619411) (lf 3277079) (lf 1022431474689376278)) (node (lf 6641602578041397330052) (lf 827491) (lf 3383707) (lf 1044959920468590648)) (node (lf 1466419) (lf 17114718439) (lf 125355869110316) (lf 1466419))) (node (node (lf 204817) (lf 7047159881) (lf 2089211) (lf 1022407284762116108)) (node (lf 118208171532435) (lf 1761367) (lf 3522869) (lf 127558583386138)) (node (lf 7046766629) (lf 108203214782563297027211302) (lf 1035926879402246196) (lf 140752723673156)) (node (lf 1098979476296319140) (lf 1153052362061512880) (lf 16912859260) (lf 1098979476296319140))) (node (node (lf 7379454317793767374980) (lf 13893197963) (lf 1153061709118619886) (lf 124805575901198)) (node (lf 14563942553) (lf 1549287205854838808) (lf 3211609) (lf 1022418281489170468)) (node (lf 11611234467) (lf 109412288176133264657432618) (lf 16644087928) (lf 140754334449752)) (node (lf 1126003273486450858) (lf 2056403) (lf 17047126068) (lf 1126003273486450858)))) (node (node (node (lf 1138821) (lf 1613893) (lf 8121147495) (lf 117661569302606)) (node (lf 1140973581) (lf 8781650092566125297862) (lf 3162383) (lf 124808529051668)) (node (lf 11476967587) (lf 2072797) (lf 3375481) (lf 124807187660848)) (node (lf 1071953480082866342) (lf 1941709) (lf 16912728188) (lf 1153030368606601272))) (node (node (lf 565253) (lf 8486466157489772093574) (lf 141303956185305) (lf 17047519332)) (node (lf 1204243) (lf 1794259) (lf 3211553) (lf 140752723296278)) (node (lf 1368103) (lf 1859779) (lf 11543814188) (lf 124807858847814)) (node (lf 12148170915) (lf 16040714415) (lf 12081020980) (lf 12148170915))) (node (node (lf 1253511) (lf 15638012103) (lf 14020088513050675347548) (lf 124807187365900)) (node (lf 1677910037) (lf 52232641372183) (lf 3547567) (lf 124807187529760)) (node (lf 11342766245) (lf 1908841) (lf 17047175301) (lf 1022438074980466758)) (node (lf 11437512781245633052694) (lf 974899) (lf 112162266251316) (lf 11437512781245633052694))) (node (node (lf 1812062219) (lf 51132727140421) (lf 17249067257) (lf 15235252238)) (node (lf 14832377997) (lf 14564384921) (lf 3359067) (lf 1022431475628900388)) (node (lf 11745452171) (lf 1958115) (lf 2080901) (lf 140754334580840)) (node (lf 137451504287914) (lf 9224480056518695862450) (lf 13691732044) (lf 137451504287914)))) (node (node (node (lf 1138823) (lf 15369609413) (lf 974951) (lf 9298194954321929224270)) (node (lf 2214731789) (lf 1712209) (lf 3293455) (lf 17181728788)) (node (lf 1351717) (lf 140202699612375) (lf 3187075) (lf 1044959919931719728)) (node (lf 1450033) (lf 16980484301) (lf 9297969755648862617644) (lf 1450033))) (node (node (lf 1105927) (lf 5436416071) (lf 9445854497302812360920) (lf 17047715964)) (node (lf 5570207763) (lf 14698569875) (lf 3195173) (lf 124805710135322)) (node (lf 1035920284480454790) (lf 107598678076773038304280644) (lf 1425543) (lf 127558584074344)) (node (lf 1482805) (lf 17248886993) (lf 963883581632593998) (lf 1482805))) (node (node (lf 1253509) (lf 14564335817) (lf 14020088513050675347548) (lf 1022439170599796748)) (node (lf 3825410069) (lf 119311441649815) (lf 3227975) (lf 1022435873407041568)) (node (lf 11879653541) (lf 13282196222757367775272) (lf 14362386518) (lf 140754334302278)) (node (lf 991289) (lf 2007267) (lf 8486430114392524308532) (lf 991289))) (node (node (lf 9887797105876965343236) (lf 114912724033677) (lf 3416479) (lf 127558583386126)) (node (lf 14765260940) (lf 104576584825608357357961290) (lf 3424613) (lf 140754334023716)) (node (lf 1417261) (lf 1859787) (lf 139653278638180) (lf 140749836845070)) (node (lf 12685058221) (lf 8121131061) (lf 15302344804) (lf 12685058221))))))
set_option maxRecDepth 524288 in
private def p13783 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13021ecc51307b1122e28783d880a7123402944858916014a23ec48500a5005623e801488bf112422f445d88921172332c4490f3d0c06225830085ff112c17f430388960c0a1a0c32f06810d0e197834289e3113c2784385889e0e121c1c335070507a622981e8859b05b416644fb866613ea2bfc04d0f7d155e1db87c483df114c0f7413b809604ea09fc04b027d08d602682348473013411c4233809a08ca118c04d046108de026823688e3113c238446f889e11ba236c44f08d911ce2278472826300ec098430588a20c12184c45106110c1e2288306823b0ce408e4355866a0d52068c04901a1034e02480d2811f00e4047434986660d221a9c33506a50d4619a8350825f00ec0974133807604ca09ac03b0269088601e822083e3114c0f841f388a607ca0fac45303e9119e22487a686970ccc1a5444d889a119a232c44d08c9118e2268462804700ec011434787260d1a09ec04b0279155601e87b68aa3029405487868187014c06184a5090914e611a8337042a0fda29bc3f7018214861c0837f00f61f2228fc1db092e04943c6834d0f1514061ef83e7087d09be17a8442805300a413787f889ff03ac0748442899b0fac1f1843f088203c40f2402380b2008c09944bd88020e2c22cc44908b109de19a84cc83ef07dc13b84f10aad07de27f81f7097a121e21187d883ef06fc27f848700be01840fb820503ca147a263c50d098d07de27f827702ea14041f581f68a0313fc01e83470fb215fc27f87d9090e017c0df806103ca140228fc03b0f221e0c0e087928a0300ec29c81db024a1e3a25ec03b0aa2102c25e44b1896203ca22dc44908b513fe13b854909e3108c1c244cd86c610941c14497824a125a25fc03b097b06d40fc81d0892f0e3419784050362076c1a081c30a0214342664487807200ec0d1816d03190f960a1870e87c31fec0294385875211ba1c1c3a706a50d1e199840706ca0d1a13bc277007200f41c18385050a00e401e83e10ab10e1613b8039007615541c283c3031a0f0c29b803900760f921f7c50d0a010f9639186ff030219921f0c7690ea209e433243dd8082147c24b809286f314542438052854b13ac08684d3097909de13b83dd07ca1fbc2aa836906f20f841e683ef09fe1ba4152843d0fd5115e02984bf024d0bc624b851f096a0432152c76907ba0f9427f86e9014e10b43b7824b01ca0a94274851509e20bca13bc3dd07ca1fbc2aa836906f20f841e683ef09fe0d8c216828b0ed21ba405385210ede039413b823708ad09de3b4876f04960a2c16782f109e2145427482a704ee115a2adc0e900dd09de3df875104f209dc332877101f61d0a290c7690a421a0c22b829105b61dca290c7690516114422782370ebe0a343f444ff8f82110c223c0ed0eed0fbe1bc8383009a0a64389843d088e0fbc22bc7690ebe0a3c34143ef87de012402683e505ce156c3b782d50ebd111e02486b887c30f843f8855506ae1fbc39983dd08020e2c197844707de0b24163821706160cfc27f851d0a4e115a244c48900a513be27784a58a4212923fec30d0c211fee24784848e670f0c21e87fd01661ccc3fd87228ffb10f41e183690e661c8c389806f01de1fee10686e88e27012c02487330d72075438946298172033230dc61b063a18a23fcc23505391fde20285118a3a14441ec47f58a2a13c23f9c51f092d1fc6227863e891f148424747c181de1dde058806e8aab0f843f7837907920f1c2aa803b007a1ddc37f833d0ea1155605a83dd07ca11040b287c100de1ecc1bc83ed07ca0d4c02684530aaa1ddc389834d0ebd1fbe1f2837907ba0d9c1e3825f087d1fb6059806e87c30f843a147c187ca0f7421f80f108810f861f087c08fd7082439947e986561dca25fc4bf09091f06227863689131224062850b095113ce02987c109e51f9e12580e505e60a9c3f2c4f10a2a13a23f1c0530912142c27982f28fc315fc2c1806e87c30fb41bc845307ba0d941f083c90692061410247df81e201ba1f0c3ed07ca102c1b2844103920d22166c1a3075a0662162c2c507c20b323eec21504260b0a0f4c1fb03d11f6e0de81bb04d11f6622783b508dd1f5e2278429075e11ba3d2c44d081a1e923eac0b1022113b628e84ec8a071434281434f86620d3a3e9c16503d90afe0fe8453062e0e5415f44b18a3e12c2284c7c100a50dbe284836e8f970eb40ca452588a60fd40dd81bd0f960c2223fc47f0a491f460ba838889ef14bc27b47cf85720aec01647cd88a611ca136c26f04da00b227dc15d02ae0d2209ec335067204f2240c48109f51f2e138802c84d309ac134802c8f930cdc19c802c89cb143427247c788a607da3e2c17503310d3e112834e8f8713dc29785228f83142c24447bf842608ca3dec03b02ae045409947bb894a148425b41ef836a07ba3dcc41503991ede199833704411ed60ac815703151ece025815b00dd1ec60f581e5081607423d7c0f503a112fe29084be8f57055c3d547ad81da04423d5c04b022a04fa3d1c26100dd0af615e83088f430cbc202838d0f41080e22682030f45135619983468907120c26a47a98666087c1a547a788060e4422c47a5862e118a3d1c31708cd1e86092834283d305c40f941e783d201a40f3479f87f60e3c22c479d87fe0784219479b8722117215fc40d08cd0af615e82bf0059) (ReplayFast.packedGroup 6 0x106c3ef411d82520472415c1dd083610c23ddc0dd0f7514e60268538898b05a4262447f81be11fa238c04908e11fb606f882a81b7027441940cd81b60332040c09d01011eb606e80c48f4f025c3d34139829204e2093c14d024d07d620b81f4868b058c1a2419b8402066a0c8c373032115fe12987ac830f057c0c344fd81ae13f2242c42909091476128851c84f709442bf41b9837209ea3efc1df0861103e211840e8f4705943ef434584ba0d12209c12f082604c2203c407069113661db829884330e641e54009806e13641bc8009043111fe0e080ca871f059c3d1427b836e00b2132c38f04ca0c3413d447181ce1fb2207c47708e10c660f084bd08fe07d20cdc319081d019603380648327066c1be8192868714a41f7834290a70e9c1a847bf81ae1efa428c48f1085213e1c98348909b05fc09a484b80e6212a3d4c39b0f51212e04b807e90930954037483380ee20ca423c103022112ee28484bb02191ffe0238488868b0d141b54133825e1ffc09944ab8172035c16784aa908b02e406b84a70189210e03a807e9073037441c4841847e089a15bc2b7060d20fe03681ea907b03c43d9483b85fa13c623b84f0907302e43dd483784be0bf2010c0470f81006600c802100dd005e00b801f00dd20d60b4836a86a70ec41a947fb81ba1eda0abc1570ff520ce1478092891300cc2444831806603841258488810301cc13c8080905f0ecc239482d87f61162066c2d5019920ae05d81c1018d13be07080c509de0bba414c2b505ea102416447bb821a1eec06247a3816a1e8a413c0770121209616a86b4903b1c5c106872483230e040c8481b903a1c9240cc0990cf906460c8879f031d0e8634480e10dbd080e1d083df0405020e13c80a30105177e1a685de8df720643a682450ec90f9640d83e50df5208e07280dd0d311ed63da813e904300ec01c8190903f01d403e479f86660ce43cf43138626088240ec69103821bc240dc14f02921baa40cc24d04921d1a22bc11308ad205e1a687368e3f1c7c23e4815813e029c32e471f894a032a380c7010e3e0514387470182a6052438042db84aa0b6a409c06b00da07b2402c333066a05a41b5806b03d91af6199833910090b96395872704f2195214ac6c10d7a0704343423387ce0fc419a833705ce0b9414a8232902307842ec455586660ce40b181328a1f143c2aa42db866a0cdc16d8234901f09f412c8220901b1bec34e81c10e5d202e397820d0e3d2026377833d0e4d201e05782ac900b0584099476b8dce1cc410687208d671d643b582d50d65200e23a8470900313cc177437186e20dd40cc47ff873a13520adc15b027d1fee08a812e8a370d5428d83508ff30d2c0b184d48a4b0aac0558286857b149415e87c68a4b0fd429242bd870e05e40bd82bc8fd305a407687e887b30b2414182c687a304941ec43cf87a20dc41e747c388be1f0c28547f187660ca43e6431f863e11ca3f7c47f0865149618482730a491ea620887a887b31e440d883d8891706c424547eb856a0bf2314c2b7062218a2093c1c1024d0a8e05382a282730d3409c47e9887207b2262c43d04c60dac1a5843d07260daa242c3af08e5068624284c5034101a603482fc8817098412f806d00d6102c0f5406580ca0bf2182c2b706220c123f3c3db07d20b1a3e2c0ef05f90f7603b83dc8f83090c1bc440f881e11323dfc0b90189046608c81328f6f02ec06247ad852a0b8411844ab89fa12b425280c4891b123425547a780e6024c24c848f00fd1e7e0af81328f3710540e681d10f27058409847918362076c0e140b181621eb23c7c07701251c361258764854b1d54386834d0ed90a8e15282a28f1b18f41ac86368f1703a40f54787818200b23c1c06b03d511461288450830f061c0984777862a0b1a3b9c4a509591dc626581c48edf05d40f7445b87f6116a3b4c49309511d7e0ba87c68ea3049420283408e8706c42884733813e020a391c12503851c4e1da847283df07e40f741b583f206d237fc1df08650e2613683888827104c26a46e988060e4422f441f8362100c198841f0a2106d60da81f08d73105416446838806116a1b6c36d08bd133e245852287b3133c1ec4629882a0b1a0b8c1fb02e114be1c5840108bd0e8e1d1808d050d13261c8845886bb13241ae451d842608c228dc15d0275102e21f840b03c9134e10c84d300a514660ba819c88ff11fc28c41f587fa0d64218417182e207d2276c16503c90b6616c84ed09f1143e1cf840d0a1d14561fd8513871e0c3428687c308bd143e18c84628a1b0abc18682ff84ca0bfa285c26705fd0c06132830088a3084c11a4029803e00a215ec4510579141e05387e689fb010c314444782ca111a270c4490f350cfe197833e824f00d40934219806e0862040c031010101f6018807c80ff00c403f40838062020a066c0430199031e01980c68123010404840938082024a04ac041012904e60228138819700cc06540c980660322062c033018908a602382288457011c1154227808e089a245c52f0915134629784d0802b142c00a44938a16124a24ec50b0939137e28584e089b3145426c44a78a2a129a26bc51509bd133e26b84ce86df14341b744db8a3a146a265c51d0995134e26984da89d7134c27544e389a6138a264c4fd0a0d131627e84c8898313f4262448d89fa)) (q (ReplayFast.packedGroup 6 0xcd419c821d82ba04fa100c6a70d6a0d34356419b824a1bba061c06b107d005e061801700d601b43cd81e4802f030c00b83f106660cdc1ef850f0626066c0f3843b058d066e00b80c306660cdc0cd822083a30fcc1ef820103a1030e061863e840708743a9419784061b6a079c28b04f5030e0cb837706e6030c07983c7087611ea079c333066e005c061825b044215e401e819706ee0dcc15587a3079210ec07940c3832e030c3ba85010f19030e00b8333066e030c1288221062a09361f883df058d04b6096824f049a1d82096c70d0ed9030e06183350c71030e00c819707e20f7c15280c3058e0904023847b085a15e400c8197025a0f9400b837707e60dcc13e83cb043a0594187806b0f6203e410180e5014e0bcc2ba84f2861f00f419983370442111c13a8507040509f61998337101d08763b2834d0e15080e369834d0dc9030e00b819706ee0fc41998373066e0f7c061806d02ca088413e83ca8187065c23d842d0af2005c01e83f106660cdc1ef82030186088413a821d04fb09f4163421d86ee0dcc1e58753088e141c36d40c3825a1bd401a80190e1201140cb875b049e0f9400b83f300d6096410e81e50ea61ff40df87570f621a5407d865b0d8e028c0614203840601ac31481e484070fc4199833707be088418782c683d71e0c3ba412d87ce0fcc1ef80170406096c1f6833502c203c40f582f50a7204b400c81970eea1c443ae834d0c71080e096833302c2005c0cb83e707e20cdc1ef843f03d601ac0f1c777044104b60b081ab06720ccc09882030d7a047c00b821708f6078c09684650c7e0d0e1c58401068614ba232c3f107be0c2c163412d86720ccc0b081310d7a072400b8019032e0cd42c18641025a094424b873e881709241278748835703c421d81ea80330cd419c815a802f0fc41ef801700320b2421d81ab08f508663a2833d0de9006600b819706e60ddc1e48185078e02d40b283e708160ccc43e80f106ce1f8200bc87d032e0ddc1b984ff002e097c1e3401781e208640cb837706e60cd419c833707be13fc1e383c908ca059405a8833027e006400b81f7005a16542c287838e220d343ae44ff81e20fcc1ef843b03ce07ac0b081d08433065c1f983df0eea21f421d80f103ce07ac0b0847b03a206ae2308858825b0dcc1c0882106ee01bc0d58219025a062a24bc8170e090d9e3ba874f067a1bf20cbc78308720cd419c8169027e0d5c1f3833307be17442bb85790c6e065c1b381e309fe15542f784970b66068c3c3419786ee0e040d381968b770e041f987c70b751e0e19a816906661e0c1b5488384c621fa440c1690b9921fe0b383a48f1b0ccc19a878c82bf0ccc19c815e8f37080c1f98333067208043cd487986660cd40b4887890fb0fc41ef82c890f7195c39a82790e7121e612e836a882f1ff431f4319882e0c623c3c3f107020fcc1b98339066e0634042878690ef1f1c10248758e2a1bbc0c086548ddb05340a886ec88870f9c1ef8445077e110a096c03b07020dcc0c7812d015e01ba13fc27f044121661f883df0595212619a833705be08d2416c6eb067a1c1a0d4c38106e606340d181a902791ff63fe8632903b018c02d83e707e20fcc1f683df0a6d1c8637e87210302198a3a8c6fd0e62070434f463d87e60f7c0e7463b903a1b5a0c2c333067206140afc15f026118be1f883df0c4b096c163460f81ba027c1bc8509092212a403e860380161eb22e6c26107490ebe1c8882c86d31dc422f436786ce0da40374355875e10a41aa436f86c60dba174c049009a0ba21bec37d07d60fd43a84595809a21222b8c1370339144e10b82c4869f10741a743a5866a0ccc1b541f983f2180a0ddc163026105e60dd81790f8d0af60ed85ea83f321d42e681750ae215bc31e8595057a0ed442b862f0c4a07e40fe85eb0c762164201831b0a261f6c307434f874a0d3a43ac1f30b991f7e265879088af011422b47518fbe11ca28dc38b0f8512c6117851a894712c42514397872e1d42439c29710e3095411a486f884e111223cc47910d121b620884b290d7087416247a5872a11d43d24869872a1e921e7c3cb079e0e5423d47f9884611ca22bc14308ad1f46039809083f707ec0f944b387fe132c26d87910ff220aa061c0e10176030a079c3970fa1005600a84b301e51f6e1cb875f07e61f6c3a8485f882a0742374c6e9024a217c2934867855e0c742854265848e092c1324865863a144a431c0b909111f4623d83c88ea3114c3e8438d871a1d42430c25f0559113620683170899084e109822087130eac1c4482b87fe20aa135c25b0595021e043826b050d217e26581c28ee31dc429342bd86420af226ac39309a921761cc818c90b70ea4239431f876a10ac18f460d865e183242cc7c707d611ca226c39508991e363c686388fa30eb43e8437d86420df228bc42b064e1f32245c329105d109621285170836122a42bc42b076a1bfa42ac32909091bfe1938472884b106c37f439f8a4e13221b7c42506a10d56025804d06a905be198816e836f0cc41d2836e83370e7c0cd416f883a144208ec1b702de04723a1c41b0e8517ce0ef81db0be507ce0ba81f286fb1f1c1be838708e60fa4184483382ca07aa3fcc357023e0d222fac1df03b617d23efc37b061113ee27d813e825f0d2c3fc812e86830e2c20083408253) (q (ReplayFast.packedGroup 6 0x13e199833704b2088413a87a701a6198402780770ca5025606b886280ef026c12c80d3007a192c03b86490f1e126c253816e80ef192c03b81530136090c0598041009211c40738521016e191c24480df0caa1ecc0b086510c9e044c04981390982127a027c0d304b200f43258077012a013c049849b094e05bc3248049088e195406f8646812b034c01e864b00ee025424d84a702de19240248521016e0314323424181de0b1a0a8c333066e097411082750f4e054406983bf0cc505be3df864682a3197407a8738817b0dfc1b9828701560e8c0d6407b86660cdc36e825901a6088432682750f4d004603d800d02a21b8414f837f04460ddc14c823b06660cd419c8337062a08840368011017a1872008c333066e003414f837f04460ddc14c815100f61b8418a822100da1a2418b82c104761b9436f8643013a010419a83390022187c05ec13f032d00460708033047e100429783430a4e053c4188053002202fc05e84e3045205bc420423b86660cdc12e8207862a088203dc151001a0dfc1bb829f013a010401e83e707020ccc1b98339066e081c0e882c101f201ec105822100b601ac036825d103a00b405b822b031e1f54119c10308e6005a115c333066a0ce4098869104561be4418813f07c908ae39d873f029e20c2105c31503a1081e07b80f50e79054614f800d0616054435d81d101ea1b0a0c4c3f106660cdc1ef818883a30dfc1998373066e0a1c3178220832b0b74196415186160fc4199833707be054413a81898c4a08820a8c23f013a0a8427387f301b503a604e833504f60a2c15083dd09cd034e199833704b209fa066c763051e1d62064c6b301920b4416986ac81931d5416b86b0818f0a44149875281730954424400d801a1a4a021c3e707e2012402682e680270c8c23d400d802600343938151029a1c640e686f2802703243a3800d0e4e037c06686ab0172034c32c80e9018e004c02140e9801a1c9c1998339037e07043798735031204d2069c0cd0d5602e40648747001a1c9c06f837706e6028c02180c7037e070437981cd0aaa0f2a021c043001a1c9c06f80330952142437d81d5054a1c1a066c0c90e8e004c07484a9019a003439380df00660ccc19c81d10e32065437986c50176031c0df87bd0aaa04d439a87070e9a05fc0c485830cb2123c069419581d212a400681950e4d07460068727039a1bcc0cac7ed0d8903a60648747002603243a380cd001a1c9c06f803307ce0f7c28480470e8a03a412a82570e921d3422280ed885e07e2074c03301921d1c066800d0e4e037c28480470e8a001419a8337046a212416784ef0e91033611d824b047e143c3a440c9801a1c9c1f983df0192073c0e682070e31032600687270192033436c40c9801a1c9c06481d3087e1c1a064c0e90de61b1405d800d0e4e037c06480c70952124c38c84970cb2060406940e98d8a02ec006872701be032406384a909260ccc19c81cd026a1c640bf80d30cb2062439a40d380ea028403e40c98d8a003439380c901be00cc1f383f107e60fb4199833907be07043798735007607342aa8023026a1ef40c487190e9a05fc38386590142011440f849106f2102c29b40cd841a1d3c1e28718819305540a8874d07861c62048c15300410036048800d0d8a02ec25280c88123003424786c501a6196404880cd0e3102460508091103d033606686d9037e03b427640d3892e1b64066c6c5001a12943fd40a981ee0b2a048c333067205fc0c087930de5004e04e8678801b0064383800d0d56035c2838033008a12b4048847d01a6196405480130e8d02a61f98333067202a405387190db205940c380f501da1ec2009c4ad001a0244355870709861374066825f04a609843a487450e9a0b5409c834d002608aa066c00d0d5612b405c83e707e60fb419a83df01d21d241198539019a1d12074c707001a1aac28384ad012214141f383f307da0cd41ef80f1028a1d3427e82cf0a721d141a682fd085a0d7a048c6ab066a0cdc11d809101d205143a682430e8a08d416784fc828b05a421e85cc81d308ec1f383f307da0cd41ef8749048208cc232409186660cd4048874681a7126433c80970fa1024612586fb0e9210f441a400d86ee0dcc1468719001a02440ca83ca8123082c36c80e907e20f7c08180d305ba0b22006c74f0e0e0a3438c814506ee011401983e7077e1d34205800d08e60244279847c812303843a4843b0356079c23d816103a100362618499066e15fc3a286790272026c0068090851b1d3c0b280e90e0e011401983c10aea1d340f281ab02921d24070847d09fe0fcc199833907be029c05186d90cb2061c3d741958e960f9c1bb874f06fe0fc41c08333066a10e41df883507821d1c12b8263032a1d1414b82e30e920b4414685be8a0f05140a487190a0e1d322c1c045029211f22bac40b07821d32205c23b0816090c287c8490e89141e1e0874e8a0308ec43f86fa89ff0f143a344f3814a028436c8659092f03d439a41cd87e60f7c0c281cd0f3d119629c874486270264052867283370824392401788ca16ec0cd8377070217540ed8017034606620cdc5bb06ee0e0419a83130f5606540d1815e802f168c1998609002e0ce409a819b0ba911961c083f30f8d10fe19a833902b204fa189c0170c790c3e1f9875e85570ddc1b983c8854b) (ReplayFast.packedGroup 6 0x3740198373001a0004160818906fe013c14380b504ea096c01e824300ee025423e8489094a002c065807f037e19243cf80490c9e1e8c23f865480ef0dcc0068001058206241bf804f050e02d412d803d02aa053c0a480770caa20f43284077801a0004160818904ea0044425873302fe057c3374051813e1fec3b48842809f0034069801100f6003406980010582062413a8011009e1a5c343866700ee12843f984eb096a043402882a101d20a3c34a4077801a0cd406d878f01e61a52027c0ad06720ccc0c3800d01a6000412d8011007a013c3d18077016e031c35083390666061c0068001015a00f412d87a3052a034c36483f307be073c1bb837f066a03ac424806f0532059c0ac86bf0d8e1b3c14785de818f02ec3dd40b780220374006800104b619d4335867d0cde19a40a688490cf6011c11f80ce80ef20e4008404f80220374024804d009e20e400680010582062413a80110d5a19a411f8076809f004403d88390d5d0006126800d0476000405b8149009e0064380801907ca061438240b7809e000405b86bd03921cfa000c0010d320044411804f018e03b4006824d04fa1d84053812d026102ae428847c8003013c006824d04fa04b406380ed00220394066800101ea12ea000c24d001a09f409680c7000209d40668333066e0884036804f01da004407d869101ca00cc06780950fc61a84216878a80a701ec0084001801a093413e801100f60934006827d025a02ac063800100a6003413e86970d2a0a3c3334053849a003413e812d009e031c076801101ca00cc02984eb054e035a09cc60300fd03d601980310c8d03b600c80b2800300440728333019a035c15084e9094e1fd417980010d2a1fec363400189ae0084000822906b2159206bc01101ca003413e8753008e1b240678696819b003413e8011014e205407d8738818f003406b824c81570044072800d049a09f41998335066e1d9405380ab04f60944228828b04420b3c13a80c681571d6c0238011001a093413e8765014e0394096869d006603d2027c00d049a09f4096801106660cdc05580cd009e03b43b28661014e0a0c34e8221006609443ad804701eb11f425287fb0d9d03b6006824d019a013c00880ab04fa04b4199833701da1cac32a868f014e0a0c019822104a21ca4023847d094a1fec36040ed849a003406683e707be111400880ab04fa04b407a80ed0ec21a640538131891202ec36540f5801a0ccc19b83f107be1ddc110825107ce111402380ed0ea9033e05d8488819b0e041998373066a0ce40a080cd02a605540a781490e2a1bbc3818131030a1ed2066c141066a0ce43978147027e1c3a027c011009e0824397404f801a093413e80cf0022027c1f383df088a02ac09680d70e5207e434780cd009d033e1f383df088a033c0768698819f00441f383df088a02ac006824d04fa04b406b80ed019e1d5206bc333066e094410340cf82aa004404f803106660ce4023802108fa124425287ad019611fc00581bf0df2213403e40cd81761ffa063c24b05421f9417740bd814a027c32940b780320f92059c047008a1c22055c0e501c61cb204dc141027a0f92043c2f1104d01ee053881880ef0a3c15140738eda20943ad40678e3a0834395404f8d961b3c21786c0802301dc0558011001a013c07c8676809f019c01e804f04a201ec069807280cf0fc41ef8240809f013c0338111007a0f9c1bb83f107e60fb41ef867701ea08cc29b406786660cdc033808680ef0034008809b00ee097404e8333066a10dc1b5815d0ce2074c33a40ab802219b204ec43910f1026e0088680810f08841bf83730a4901de12e83f106660cdc1ef81e280d70dcc1bb83c6809f0cd4025867b0cfe19c41a6856c80230034008804f001a026c19a828b04f6031c06683f106660cdc1ef8077058e0c5407b8221103a019c035884680ef0cd4145827b018e03341f8837306660cdc12d822106fe0b0414383f3060e01dc06080ab01de00f419c8087005a0164025809d022203bc193883a813b0ddc1c08333066a0cac17a819d06d602f41e7409b801a0fc413e83df058e026c069809d07e60e043e38552813b0fc41ef803d07ce0fcc1f685368137096405980d304fa0124077803d06fe0fc418385210136033c088409b851601dc07782fd081e005a03bc1030329013e19a828b04f61b6c14786dd01a609f407f4011801a0ccc19b8011009e1b6c128822104ea01dc06987a70c9901de199833704a2088419a845104f60ddc1bf83f107be0a6c16d82e10d460f6413a864d109612444228688809f00341998337009e0964069822104ea01dc3d3865a80ef0964069827d007a01ce02683e707e20fcc1f683df058e212429b404f801a0ddc1bf83f106660cd419b83df009e0974110807304f601dc14d4073801a013c11d807303a1013e03d804f00e703d439b404f80f61a54027809d008200f419983370cb601cc10582210312016c036825b0eaa038407c85210d8e02dc3db822b095205fc249807c80f70ddc1bf83f106660cd419b83df04f6094414d822100ef0b6c3bb404f86ee0dfc1f88333066a0cdc1ef875304f60944228829b04420b6c17082750d5e1a5c1ec87bf0cba12a4249884a80230034008807b02a2013c1bf822306ee0a641c0833500ee10fc101819d0b8501de1bb83730795)))) (q (q (ReplayFast.packedGroup 6 0x23e0268353045e046a014c029011d04f62e785c7061a16f209dc3df07e60fc4052413980b6015c17e409387e60fc4049406d82061f52034c06d00d103ce16d80f281d30564074413386e60e040c7412d84aa08da040c001032e19b436e86db01021932067c0dd019d04660998119025903060ef81f881270304049411b823600b2098c2b5059504b619c83f6806700cc38f411580960452095c51d046208541654115814e00b408a885e824f0cf40c085ae80bb129402e412389560bf2089c4fd0ee61efa088c25505be043e07582fc821b0dcc1bf82848007091400140ff855e0b6443340f587c60fd416140f386fe0ddc14c4081847a084414780810452138c24a40e9823604fa072c61b0c65036e138827300590366190830481af077420d843281a7058c0b4806281a3041c084810f01a103361b084d4816709ac16340ab881e07e2002c0050fb502a60028388814f00140dc40a5800a14da050c005088d0266002826c812f00143e74093800a1f22016c005005901be002806e806b00d422b407f88061ba200dc4150395003e1ff842480130ffc3a1400384f20024248807f0006003c00d4089873a104410f87a902560b2c002821f05761f3c13480890511021e02b8055022101f6089807680c710540e74031806202aa030c099010d017e24e84df0126003c113405d848a00dc05380e308f900f61db8518807706c40ee80c68073001405a838f0f461102017c39306ca101a00ec0050092156a00dc03704f209142694005812e14f40598005012e14ea002c0970a920074030805f03da00ec04b85450806018403181e101420cec1c584bd0a52149c29683ef0996136c241801b06ae0dac218838d06820cfc21a83d70832048c12381c501c21f5c1e083bf000a083c242802f064e157a017c05f00ba00bc088877d0aa201040d0400581c200bc0028039005e1de405285311001001604f860f0006001403e87690f59006e0f080a1097a149c26d81f5003615aa01dc0a9012e151a00dc429012e006c030813b0705007601e8829012e017c00d801d00c2018c09d81e504ee08d40308097003604ec13b803d068e02a401d85490a82150c23b851f03ee0e6429a40a9862e11e405440cb862e118a063c4050e4502a620680a8817b0e9c1b740b78fbe149a059c415097d028605085668153017c01e8063058a1fac16540a1807600f420883930695025e04b8576813b0cbc3fb4097813a13c404b848b0a65025e02f803d00c6025a04ec4f10ade02cc1f4809d06361c4a04ec09d0ae60fec01e805f09e2018c05982b505fa0b1418580a10076157c2b180a90a2a1ea42ac40b3816613c402f803d00c60b2417e88570a6502ce050809d0ae613c402f803d00c60f6c1fc84110a66215c38982fd06360b1418580a98abe158c2ae8567055e146a050c4f1007a028418882c48143017c031831f05f9027629984f100be00f4031885705fa0c5c162409787b60fa421582fd05910256025838706f60672048c251042501ee0de875e80ef049c24687ec802300440108077001603ec36b407787e20044000821707be02a201fc70f03aa1cba008c03f012e028c33e8011007e028404b8672802300fc04b801080a7000410b833d105a20240ea86a4809f000410b887c807f000410b83f107be0b2c010864d01f2195a010c07b06260264008c3c50d010036000821704320d34416400b8002085c42c40018022008406e80330016003400082c1031209d401f80d3017a014c03b8095096e12e402786530122196a04ac011001a00fc069800b017a008406e810c80ef00fc0068001058202540c44053802200fc005810b00a601dc1df876a80ef014c008800b1015014e008800d00020b0401f80d30042062413a814500ed013e24784a5027100fe1b9837700160f2c000800d007e10f443c403f80a6004401080dd0066002c006800104b60ddc1998373066a0f3421b834506d605040ae803f04f602cc02784a706f2027411f872b08fe1bda04ec0210dea11fc394404f80a60044005800d00020b040c4827509d2013c153823f0e360834394404f8022002c033403f86fe0ddc14c800106fe0ddc16d829a80430034008802100161a341b98377041a1a3c34f809d07950086006800101a60044160810b01fd002e00680010582062412d803d06fe0dcc0278287016a0f0c005869d016e1a54010815502921a3c41e868a80430044005800d000200fc34780e3009e191c04f803106e60b040c4837f050e0f0c34e8275004212444218686807f0044027800d0002002c323809f0062096c1b982c103120dfc14383c30d3a02d413a803d0f46199c024803f009a212c3428695092203643e0400b809e0044005809f01321912005c01101ba0034000825b06e60b040c4837f009e0a1c1e180b5007a002c24884a701961efc0df879f018e203435a80490f45031e00680010016124425380b70022037406581bf0f3e0b040c4803306e60dfc0278287078a1d7437e814f004102de006800106e60b040c4837f009e0a1c04ac335018d002e1b9800d00020b040c4837f009e0a1c19a8095001602dc32d80c7855209ea05bc09500160044006800104b60b040c4827500a2212c41c866910921b1a04ac00d00020dcc160818906fe013c14383c304ea004403bc66100a21b3a005c0470022) (q (ReplayFast.packedGroup 6 0xdfc1f983330672061c05680fb10be006440d801d078a0a04236804f10c2056405c81050b1d007600183330672061c07d8053001a000410b85010032206c1f9885f06661b5c37886910d8601bc3928021029a152c0674019800603ec1998339030e0202001c38106e6000c00c801d031e008e0118126803b006431d801900060ddc1b9802900460584042808b0126013c0af801c80530e041b9801903160ddc00183cb050202bc1f9885f002e00341bf83351026065c0ac8029009e0bdc05c869102461aa200cc0170032118400683e710b611ea001c00d06660cd4001816306d6098c0274003800618ec1f9885f001a2012001c00d00320efc19a8001042e0e041f9837307be118407d81cb031a013c13184c5074a018c0ae8069000621d4006847b040a05440974003808e000403e803301c6000c033403380021b7434486d501be000a00cc741003203ec019876a8033006400683f311021734069816301f600961c08373031a1d44390859c80330ddc1b983cc802f009400b83c50e8203ec01283f3002e02d400683e706ee0dfc1f883ed07be013c18a8050802f005c07b802507ce0fb4036813a802f006400b80ec80370034000821707e60ccc00d806f10f605a43924019804a010403581650031020600683f310be01de0b3804e80830034441887f001a000410b83f10d72204a00bc317004a005c018c18501f6014c1f98063001a000410b8501008a05fc0d48007008201f402782db00620824040403f87c200fa018c001042e1b5436082e501c600c2029c00d1106013a00bc0fb004a059400b806b003306ac02740178032061400688830782070400b405190c2029416e80ea804b0c5c027800d07ce0fc41f983ed07be009407b8052804b013c006805100ee0094041802302660214049402387e60ccc19c80230269020e027837306ee01dc1e5815f010601441c0818b024e065c31d800d01e2004c17e4083855601de028804f001a0ccc19a8263106a18ea029c02501490146006804f07ce0fc41f983ed07be009407d80a4808b0e041f98876807f020c03e4007808a001c38186eb0d1601dc35f403982ca00341f383f107e60fb41ef878b014900ce08c81728047052c3dc401780021d9c331814300050036005804f007201340258049002e0fcc1998335006610ec21b80f90f72008c40d854d0a9e003401f8200806700cc3a040398016005c02883e707be03cc0778053078a00e2029c0e5002e014c19c83f30f720ccc07b8191026a03cc07e8437024d03f6029874081e70394221805081cb014c072804e80a3002c0298017009e03bc1f3837707e603dc07980fd0f72073440d87d500a211cc2f740fd802e0be405040f3802e03dc072833907020dcc0c7833307e61ee409a805c81cb10ec3a0405d87e61ee40c8810d0002085c38b86910de2195c43d816f0e4901461f383ed00a1014e019800a80a3040c09d403381f2005e00b805d01ca013c028843700a600ca037c0010de20cf439f4053809601241f98333039a018c40d854d00a61cfa020c04102aa052438140418e5e051c387403380ba01441e2804f00a210dc00082170df6039402e801710520be417d8335066e21c402081cd103601bc36b869101360084071803281db066c36b40e78002085c199833506ce039a072c05d06660ce400b83f301ca217c0c380fc81cb017402780f109d901760278051002e10ec31d40518e82005e00583e707be03b4028801707860f14220401780ba11dc00b405d81da1daa028c0ed07ce0f7c02e844108ee013c17a837f07e203ec07983090236039402840f3862203cc19540e381ba038c347405d81da013c21b805d06ee0dcc0e683cc80bb03b40278437066a0cdc17a88710082000437387670dfa1a7c3688731029a01743f6417387020dcc0c68001042e0ccc0b940ed809e10f408c843b066a0cdc00c82f507ca21c4076815300221b9c34f80cf0da1049e09387168233000410b83e707e20fb419983df02c2072408c412780020ccc32b86f1024e1cfa041c001103e020c364414b8002085c1b9833902c2104a0a1c6fd02861c4201ac6fd006a1c42023c1b90dda052c3774041808e010433d41cb86660ce42aa81ff0375070641183a083731bb438a41a783f215a41ac856c82e70d9c39085ae804b0ddc1b9802482230ddc1b981110791016602d80590749044644083cc81d703ac08888370531009616e8024825f076c0ef858c804f0e4c097402582be043a00fc027003e00940b980a8832f0a04403412d825a065a06bc3ff01ad06861fd84030bc5065e3ee8238832b140c2b8834e812b0e6c0ca4005861e0e5c04a8004832b087c208812e831312f422c83910b5d06062ab803d009601ba086c001042e043209fc391027d05f61fe8430822f1eac08b819302f905be0e081810b3505a6408861282cf03c43e9415f84c6097c1e5415987560a720a9c001049208f43ad40518002197c371869b0d9a1d8c13c805082a30ea428b406f834a069c037413f871616ba03ec6550c96191c327807d0ca1039e0f5857a81b70c4406d40a3876a05d4074819c80bf13f402f84ae8007028c001406d81ce01b2079c0f3027d027e190837c8073097c01c4031813e00c20a2c40306d1050621586fe827f0dfc1bb829a82370cdc19a837f06ee21ca06dc0db056d) (ReplayFast.packedGroup 6 0xcc00b85b3002a149c265817507c6007c028403386360b3c068400d83f61dbc002875f02f2006c09f8041001a148c22e8189080600ca00ac1fb0ede00143af8179003604fc020804b0ffa1172006c4f703f61dbc002875f02f2006c09f804107d606bc00a80530fb211dc006862d097a149c26581f90b5a00ec2f3400d88920abc286800d08b2149c210860d0a21014e2248633055e14342d285db00a6185200ac04103f61dbc002875f02f2006c0d783e302ea012c3198017003e04fc2d9863309a213dc0d7804f0be216042be861508060c34180845f05fe0514294852707aa0acc1588113098e132c0eb81c3026e04843e58015033e01d403c8182809f01742f7401f83b217d400f804f07820d8c10e87ca80bb076c0d7807d00fd005e30585e50b5618ac186801680970eb400c404182f201ec020401b87d60f8c1d6817500360e4c27d819c808f0c540984037804203642d640338bae0c342f3400b85720aec0058036805b023418a810080470f4c1b64019804605040da84f103f207a427881a1005a009404f841b0c42185c2f085a90b8a099c0d884c90086001400c85290a46182c27284f7061a099402584ee8047050402f4011837e0084011801100c5008e0018062802311cc190806b08e60c840a081e9004605e4008402383d2015c011805f08960abc029806e8047104400d401180ae017c22582af00a601bc02e8393082212cc27d801109f2008c433817b033a00ca007c4f103f1000e21181f907d60fa400182eb07b607c402381b50182079c04182ed001e11ac3c2878900c21dfa007c3eb00420fa400182eb07b607c40238106800710a41f58021013e1d7c2e585c701060abc225842303f2008401281b50662000c00785dc800710ac2118021036a03040f381e9004a020c21483db044a000c185812d0f2a1e5c211846908d610ac1f5875f0f8e0dd4084806900ca043c0d6815e8107020c21585c481070fac3af40818892107a019c033027901f6019841680ef00cc2f94073806611ea037c0330c6901b601985b480d700cc3184067806617b2031c0330c09017e019862680bb00cc30c405b8066173a02cc0330b3d015e01985b080a70cbc02940558176128c0624053884210141e84035806a17da003c00706a100ce3d2803280a3031c31b4003883a000a023c0f9058d00d602385b8805700ac01a401188a60042027c42704dd012e05f80bb0605004615d81bd0021011e025804708ea1812025c04b0bf6013642b80208097012c0fc80310bfa008428a831d005e17e2025c477008d012643285fc808f121c02388690c09011e22a80310bfa07e402486050bf20fec4328046809300bc0104047876a17ec215846e808b06dc0b5819480870fec3f784c8806b0ec42584027806a009a011c0350045010601a80da807f00d40444013806a004a01cc035013100de04b80358af2154c29f835500961d7c0518192806711340fe860680630364010402f859a00a2016c1df057900a63d280250b420ca4018802903be00b41d7852d0906083c0858106805b00bc0168031804a1812017c02f06520094207819f065220bc1ed8855076607e430081df07f60ebc29384db025207d41ab85b90bfe06641b8834902ee045a017c0250b4100b623a832910060f6c1ca80ca80530ca40554027882a029c00840258fe20fa41f583db06520ecc3fc8517004a07c407c80b30f8a1f9a012c329020d0086010859080471044016821b004d008601081ef02ea1622010c021057e165a010c1e90b16100c0108587004a164c26485270046047c0178393096607e2012c1250047100c3c884cb073d00861f184150812104420681710b1607e42c985970b0e0ebc29384cb007500061cc8000803f0bd4437401d843a056c222401b86c20e0c0ab884e8033100c3b8846680070894001401783b601fa000c001003d004e00080a8802300041fb400d880610042ec400b822a0472003c3eb011d000e18e80fe8003002c18b8001000e0fc41f38003001a016c3e282e90022021c193847a80230fc400083e7000e000c006805b0f8a0ba402c8055009a012c1bb8373062a00441568325079202c40e680e68023005c0004007862e0004003800d00ae015402d800305fa0c54008801900260ab200cc001000e003402b805906ee0dcc1e58833006203b2008c2cf001a016402681530092004402a805b002e0ab414586b70d021d7402f869e802f003402c806a8007000c0004007801a013402483e707e20ba409c80c90ac1000e0068059009a01241998335008615840d380728003000c0008017003203e400d81cd000e1d0200dc00d0186028200cc0530007000c1c08373002e063c011800307020dcc00b818f00020fcc19983390376217c00c83bf0fd2017200cc00307e60e041b98017031e0ce419981bb10be00340888024802f03dc000400381f2000600b80010006014c3a08019039a001e1e2810d0035000600180530002085c1f98333030a0064031800708c20d9c3a885e8800f000c0c283f30032018c00380448033000c00b8038800f000c0c28017000205fc00c8053000e0f140d486e70eea1d4401080e3049200d2003c003002e061400c805302fe00340008037042e14040d181a9013601f400380330042038c01f4019800600340ff8076802f000c00b83e706ee))) (q (ReplayFast.packedGroup 5 0xe21680070006006a003c42d003a0304014801307f6002420c82cf085200640c485270996136c219843105d60d5c429851d003e001c162401f8ba616842ff81b1018d007600983fb00120b3c01481b5003600640c4852709b604fc2148415083200c40ef85fd0b4217e400885ff008605f4157831d0f86005c1758357061621ac0958852803700a4009844900120ea401885fd0b4218041c883af0a5216e42fc82670089004e216800300c50026004802107520502004c0090bc217ec3b785c48013002400d83ff0bf607a42d484c90026149c311839310d9002600d83ff001207a42dc8035034605b4006808d10ba17fc08f80b70979002600e8009006900760a88020801306c40ee841b003611241ff8009027e116429384cb09b6070c0e2882b01ae053c070824f09de0bbc05f84f5010202741ae401b80be013402d40198852104400c4001885200a4017802b0001002e0ff802c8003113c000800b004d00661b080cd0a3a214a008c0490bf500160028010802f184427885f70006008200ac3190bfd004e1d78527099614a41f783fb03c20494063838d0026071c0d9835b09dd000e00280028027078426584db03860f5c3ce400b8002002a008c00309e21742001c05b0ba2027c0a88003036a07a40bc831b03f216dc2e285990022078420c83af00860c5404a852905d617241f785130f41004602d85c70b8a14542de400b83fe002a006c315007d0026208821f008d000e001885a800f0024002830b000e01cc01281b50006216c18d83a9001a0064157801109c2148c27b850b0b8100461d4800f062a0044033400d800a001c039809f0b8d0026185800700e600940f481b50006216c18d83a9003200dc15780090a16169a004c4810a5600242f5845b00b10026240852b00121a0c0364009890214ac27c82af089600240118056800f001c00285d0800f000c1c2400580f6001400684f1000e010419580d0800b00340f982f50ebe05d4002817903f61dbc00d8041000e004c1f183eb002a024407a4015875a0052009c3eb07c60eb407c801305ea20a40488015817a00740ce401389e20cac083400d801a01043af83eb0ede07cc00283ad002600143b7800d000e0eb403980670022003a009c07703ce11bc3c2807d0f3203e407d87890f021dec03a80dd00a9001e006876f0ebe05e41f583ad02ea01ec22980130aae00f401c83bd07720eec0d284d901d2001c266822d00e2079c03b81810f0a1e0406a8054801b07ec3b780050ebe05e400d804107d60eb4006831b0f9a16cc00a804f0be100560fd800d075a1d7c1f5831b0f9a010431981790ede00140d7801b00f6) (q (ReplayFast.packedGroup 2 0x400286068003003c0108001000e000c0f4801307f6112400484190062174c2fe85ff03620abc19784cf09790006006800303d2004c1fd8009059e00c40058001002e00442fc400d800607a4006800b0069003600181e90026001c30080150ba5001e0018013001a005c3328527082207a41cc84b30ba5) (ReplayFast.packedGroup 0 0x42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13783 : (runProg 6 (evenMask 217) (s13783,get4 s13783 0) p13783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h48 h64 h71 h74 h77 h78 h91 h96 h106 h112 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13783 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u78 Z1545 78),(R u57 Z2951 57),(R (R (R Z5567 u29 29) u48 48) u112 112)⟩,⟨Z251,Z1965,Z3337,(R (R Z6098 u64 64) u71 71)⟩,⟨(R u78 (R (R Z703 u74 74) u77 77) 78),Z2319,Z3780,Z6402⟩,⟨Z1088,(R u117 Z2748 117),(R Z4691 u63 63),(R (R Z7127 u64 64) u74 74)⟩⟩,⟨⟨(R u65 Z25 65),Z1761,(R u57 (R u27 Z3015 27) 57),(R (R Z5789 u48 48) u112 112)⟩,⟨(R u4 Z346 4),(R Z2052 u48 48),Z3390,(R Z6170 u77 77)⟩,⟨Z869,Z2443,Z3868,(R Z6490 u64 64)⟩,⟨(R (R Z1205 u23 23) u56 56),(R u117 Z2788 117),(R (R (R Z5108 u29 29) u48 48) u112 112),(R (R Z1205 u23 23) u56 56)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u4 Z1827 4),Z3100,(R Z5856 u63 63)⟩,⟨(R (R Z436 u74 74) u77 77),(R u106 Z2173 106),Z3495,(R Z6250 u77 77)⟩,⟨Z970,Z2582,(R Z4230 u23 23),(R (R Z6566 u30 30) u64 64)⟩,⟨Z1302,(R u120 Z2903 120),(R (R (R Z5261 u23 23) u48 48) u112 112),Z1302⟩⟩,⟨⟨(R u68 Z166 68),(R u68 Z1863 68),Z3200,Z6022⟩,⟨(R u4 Z561 4),Z2233,Z3647,Z6334⟩,⟨(R u68 Z1010 68),(R u120 Z2693 120),(R (R Z4596 u48 48) u112 112),Z6654⟩,⟨(R u32 Z1407 32),(R u121 Z2933 121),(R (R Z5383 u48 48) u112 112),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u32 (R u31 Z1612 31) 32),(R u121 (R u106 Z2975 106) 121),(R (R Z5576 u29 29) u63 63)⟩,⟨Z264,Z1975,Z3355,(R Z6110 u74 74)⟩,⟨(R (R (R Z757 u71 71) u77 77) u95 95),(R Z2347 u77 77),Z3806,Z6422⟩,⟨Z1119,(R u117 Z2752 117),(R (R (R (R Z4930 u15 15) u23 23) u48 48) u112 112),(R Z7443 u64 64)⟩⟩,⟨⟨(R u65 Z30 65),Z1788,(R u121 Z3036 121),(R (R (R Z5801 u48 48) u63 63) u112 112)⟩,⟨(R u4 Z353 4),(R u120 Z2059 120),Z3417,(R Z6194 u30 30)⟩,⟨Z895,Z2447,Z3877,Z6506⟩,⟨(R u120 Z1221 120),(R u120 (R u117 Z2834 117) 120),(R (R Z5158 u48 48) u112 112),(R u120 Z1221 120)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u4 Z1834 4),(R u57 (R u53 Z3110 53) 57),Z5962⟩,⟨(R (R Z465 u14 14) u42 42),(R u106 (R Z2186 u74 74) 106),Z3550,(R Z6270 u77 77)⟩,⟨(R u4 Z980 4),Z2608,(R (R Z4250 u23 23) u63 63),Z6610⟩,⟨Z1325,(R u120 Z2907 120),(R (R (R Z5292 u23 23) u48 48) u112 112),Z1325⟩⟩,⟨⟨(R u68 Z171 68),(R u117 Z1903 117),Z3242,(R Z6034 u71 71)⟩,⟨(R u68 Z580 68),Z2241,Z3691,(R Z6348 u64 64)⟩,⟨(R u68 Z1016 68),(R u120 Z2710 120),(R (R Z4652 u48 48) u112 112),(R Z6672 u64 64)⟩,⟨(R (R Z1443 u91 91) u96 96),(R u121 Z2937 121),(R (R Z5397 u48 48) u112 112),(R (R Z1443 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u1 Z1663 1),(R u121 (R u106 Z2980 106) 121),(R (R (R Z5692 u48 48) u63 63) u112 112)⟩,⟨(R (R Z302 u15 15) u23 23),Z1986,Z3375,(R (R Z6130 u30 30) u74 74)⟩,⟨(R (R Z809 u96 96) u112 112),(R u106 (R u78 Z2381 78) 106),Z3837,(R Z6446 u64 64)⟩,⟨Z1127,(R u53 Z2762 53),(R (R (R (R Z4972 u15 15) u29 29) u48 48) u112 112),(R (R Z7530 u30 30) u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z36 1) 4),Z1813,(R Z3074 u64 64),(R (R Z5821 u48 48) u112 112)⟩,⟨(R u68 Z377 68),(R u57 Z2100 57),Z3441,Z6214⟩,⟨Z913,(R u57 (R u53 Z2518 53) 57),(R (R Z3947 u48 48) u112 112),(R Z6530 u64 64)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u117 Z2844 117),(R (R Z5176 u48 48) u112 112),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u4 Z156 4),(R u68 Z1848 68),(R u121 (R u117 Z3148 117) 121),Z5978⟩,⟨(R Z543 u91 91),Z2194,Z3572,(R (R Z6290 u64 64) u77 77)⟩,⟨(R u4 Z987 4),Z2660,(R Z4310 u63 63),(R Z6628 u64 64)⟩,⟨(R Z1339 u74 74),(R u120 Z2911 120),(R (R (R (R Z5297 u23 23) u48 48) u63 63) u112 112),(R Z1339 u74 74)⟩⟩,⟨⟨Z175,(R u117 Z1914 117),(R Z3260 u95 95),(R Z6050 u71 71)⟩,⟨(R u68 Z592 68),(R Z2267 u48 48),Z3727,(R Z6362 u30 30)⟩,⟨(R u117 Z1058 117),(R u117 Z2737 117),(R (R Z4664 u48 48) u112 112),(R Z6700 u64 64)⟩,⟨(R (R Z1496 u77 77) u95 95),(R u121 Z2942 121),(R Z5407 u63 63),(R (R Z1496 u77 77) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1734 u42 42),(R u57 Z3002 57),(R (R Z5736 u48 48) u112 112)⟩,⟨(R u4 Z339 4),(R Z2026 u71 71),Z3384,(R Z6150 u74 74)⟩,⟨(R u65 Z845 65),(R u78 Z2394 78),Z3859,Z6462⟩,⟨(R (R Z1179 u71 71) u95 95),(R u120 (R u117 Z2783 117) 120),(R (R (R Z5066 u23 23) u48 48) u112 112),(R Z7729 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),Z1817,Z3096,(R (R (R Z5846 u48 48) u63 63) u112 112)⟩,⟨(R u1 Z389 1),(R u121 (R u106 Z2117 106) 121),Z3471,(R Z6232 u64 64)⟩,⟨(R Z940 u23 23),(R u121 (R u117 Z2551 117) 121),(R Z4186 u63 63),(R Z6546 u30 30)⟩,⟨(R u121 Z1271 121),(R u120 Z2898 120),(R (R (R (R Z5228 u23 23) u29 29) u48 48) u112 112),(R u121 Z1271 121)⟩⟩,⟨⟨(R u68 Z162 68),(R u68 Z1857 68),(R (R Z3180 u30 30) u64 64),Z5998⟩,⟨(R u4 Z551 4),Z2210,Z3635,Z6318⟩,⟨(R u68 Z1002 68),Z2668,(R (R Z4486 u48 48) u112 112),Z6642⟩,⟨Z1394,(R u57 Z2929 57),Z5357,Z1394⟩⟩,⟨⟨(R u1 Z192 1),Z1937,(R u120 Z3301 120),(R Z6070 u71 71)⟩,⟨(R u78 Z694 78),(R u106 Z2282 106),Z3737,Z6382⟩,⟨(R u117 Z1067 117),(R u117 Z2743 117),(R (R (R Z4672 u48 48) u63 63) u112 112),Z6818⟩,⟨(R u78 Z1532 78),Z2946,(R (R (R Z5535 u29 29) u48 48) u112 112),(R u78 Z1532 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u78 Z1546 78),(R u57 Z2953 57),(R (R (R Z5569 u29 29) u48 48) u112 112)⟩,⟨(R Z254 u14 14),Z1968,Z3339,(R (R Z6100 u64 64) u71 71)⟩,⟨Z738,Z2320,Z3789,Z6406⟩,⟨(R Z1100 u30 30),(R u117 Z2749 117),(R Z4692 u63 63),(R (R (R Z7136 u30 30) u64 64) u74 74)⟩⟩,⟨⟨(R u65 Z26 65),Z1765,(R u121 Z3026 121),(R (R Z5796 u48 48) u112 112)⟩,⟨(R u4 Z347 4),(R Z2053 u56 56),Z3412,Z6174⟩,⟨Z879,Z2444,Z3873,(R Z6492 u64 64)⟩,⟨(R u120 Z1212 120),(R u117 Z2789 117),(R (R Z5114 u29 29) u63 63),(R u120 Z1212 120)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u4 Z1828 4),Z3101,Z5895⟩,⟨(R Z461 u14 14),(R u106 Z2183 106),Z3500,(R (R Z6254 u30 30) u77 77)⟩,⟨(R u4 Z973 4),Z2585,(R Z4234 u23 23),(R (R Z6568 u30 30) u64 64)⟩,⟨(R Z1310 u30 30),(R u120 Z2904 120),(R Z5263 u23 23),(R Z1310 u30 30)⟩⟩,⟨⟨(R u68 Z167 68),(R u68 Z1864 68),Z3205,(R Z6026 u64 64)⟩,⟨(R u4 Z563 4),Z2236,Z3651,Z6338⟩,⟨(R u68 Z1012 68),(R u120 Z2697 120),(R (R Z4622 u48 48) u112 112),Z6662⟩,⟨Z1436,(R u121 Z2934 121),Z5387,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u32 (R u31 Z1614 31) 32),(R u121 Z2976 121),(R (R Z5673 u48 48) u112 112)⟩,⟨(R u78 Z268 78),Z1977,Z3357,(R Z6118 u74 74)⟩,⟨Z758,Z2348,Z3823,Z6426⟩,⟨Z1124,(R u53 Z2758 53),(R (R (R Z4945 u15 15) u48 48) u112 112),Z7490⟩⟩,⟨⟨(R u65 Z33 65),Z1789,(R u121 Z3037 121),(R Z5806 u63 63)⟩,⟨(R u68 Z371 68),(R u120 Z2072 120),Z3418,Z6202⟩,⟨Z897,(R Z2448 u112 112),Z3878,Z6510⟩,⟨(R u120 Z1224 120),(R u120 (R u117 Z2835 117) 120),(R Z5164 u63 63),(R u120 Z1224 120)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u4 Z1836 4),(R u57 (R u53 Z3122 53) 57),(R Z5966 u77 77)⟩,⟨(R (R Z466 u14 14) u42 42),(R u106 (R Z2187 u74 74) 106),Z3566,(R Z6274 u77 77)⟩,⟨(R u4 Z982 4),Z2611,Z4291,Z6618⟩,⟨Z1336,(R u120 Z2908 120),(R (R (R Z5293 u23 23) u48 48) u112 112),Z1336⟩⟩,⟨⟨(R u68 Z172 68),(R u117 Z1907 117),Z3243,(R (R Z6038 u71 71) u77 77)⟩,⟨(R u68 Z581 68),Z2242,Z3696,Z6350⟩,⟨Z1023,Z2716,(R (R Z4654 u48 48) u112 112),Z6678⟩,⟨(R (R Z1445 u91 91) u96 96),(R u121 Z2938 121),(R (R Z5400 u48 48) u112 112),(R (R Z1445 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u65 Z1689 65),(R u121 Z2981 121),Z5695⟩,⟨(R Z303 u15 15),Z1995,Z3376,(R Z6138 u74 74)⟩,⟨(R u1 Z814 1),(R u106 Z2391 106),Z3841,(R Z6448 u64 64)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u120 (R u117 Z2780 117) 120),(R (R (R Z5036 u15 15) u48 48) u112 112),(R (R Z7696 u30 30) u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z37 1) 4),Z1814,(R Z3075 u64 64),(R (R (R Z5822 u48 48) u63 63) u112 112)⟩,⟨(R u68 Z378 68),(R u57 Z2102 57),Z3446,Z6222⟩,⟨Z914,(R u121 (R u117 Z2538 117) 121),(R (R (R Z4094 u15 15) u48 48) u112 112),(R Z6532 u64 64)⟩,⟨(R u57 Z1245 57),(R u117 Z2846 117),(R (R (R Z5177 u48 48) u63 63) u112 112),(R u57 Z1245 57)⟩⟩,⟨⟨(R u4 Z158 4),(R u68 Z1851 68),(R u121 (R u117 Z3149 117) 121),Z5982⟩,⟨(R Z544 u91 91),Z2196,Z3613,Z6298⟩,⟨(R u4 Z989 4),Z2661,(R (R (R Z4396 u29 29) u48 48) u112 112),Z6630⟩,⟨(R u31 (R u27 Z1346 27) 31),(R u57 Z2916 57),(R (R (R Z5333 u29 29) u48 48) u112 112),(R u31 (R u27 Z1346 27) 31)⟩⟩,⟨⟨(R u1 Z176 1),(R u117 Z1917 117),(R Z3263 u95 95),(R Z6054 u71 71)⟩,⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R (R Z2268 u42 42) u48 48),Z3729,Z6370⟩,⟨(R u117 Z1059 117),(R u117 Z2738 117),(R (R Z4666 u48 48) u112 112),(R Z6708 u64 64)⟩,⟨(R (R Z1497 u77 77) u95 95),(R u121 Z2943 121),Z5415,(R (R Z1497 u77 77) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u106 Z1746 106),(R u57 (R u27 Z3003 27) 57),(R (R (R Z5737 u48 48) u63 63) u112 112)⟩,⟨(R u4 Z340 4),(R Z2027 u71 71),Z3385,(R Z6158 u74 74)⟩,⟨(R u65 Z851 65),Z2401,Z3860,Z6466⟩,⟨(R (R Z1180 u71 71) u95 95),(R u117 Z2785 117),Z5076,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1818,Z3097,(R (R Z5850 u48 48) u112 112)⟩,⟨(R u1 Z392 1),(R u121 (R u106 Z2119 106) 121),Z3472,(R Z6234 u77 77)⟩,⟨(R Z964 u91 91),Z2560,(R Z4190 u23 23),(R Z6550 u30 30)⟩,⟨(R u121 Z1279 121),(R u120 Z2900 120),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u121 Z1279 121)⟩⟩,⟨⟨(R u68 Z163 68),(R u68 Z1859 68),(R (R Z3181 u30 30) u64 64),Z6002⟩,⟨(R u4 Z555 4),Z2220,Z3641,Z6322⟩,⟨(R u68 Z1004 68),Z2680,Z4520,Z6646⟩,⟨(R u32 (R u27 Z1395 27) 32),(R u121 Z2930 121),(R Z5362 u63 63),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R (R Z225 u71 71) u77 77),Z1945,(R (R Z3313 u96 96) u112 112),(R Z6074 u71 71)⟩,⟨(R u78 Z698 78),(R u106 Z2284 106),Z3739,Z6394⟩,⟨(R u117 Z1069 117),(R u117 Z2744 117),Z4676,(R Z6838 u64 64)⟩,⟨(R u78 Z1534 78),(R u57 Z2947 57),(R (R (R Z5552 u29 29) u48 48) u112 112),(R u78 Z1534 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1548 u96 96),(R u57 Z2955 57),(R (R (R Z5570 u29 29) u48 48) u112 112)⟩,⟨(R u78 Z262 78),Z1973,Z3352,(R Z6102 u74 74)⟩,⟨(R (R Z753 u71 71) u77 77),(R Z2344 u77 77),Z3794,(R Z6410 u30 30)⟩,⟨Z1113,(R u117 Z2750 117),(R Z4708 u63 63),(R (R Z7352 u64 64) u77 77)⟩⟩,⟨⟨(R u65 Z28 65),Z1782,(R u121 Z3027 121),(R (R Z5799 u48 48) u112 112)⟩,⟨(R u4 Z351 4),(R (R Z2055 u48 48) u56 56),Z3413,Z6178⟩,⟨Z882,Z2445,Z3874,(R Z6494 u30 30)⟩,⟨(R u120 Z1215 120),(R u53 Z2818 53),(R Z5137 u63 63),(R u120 Z1215 120)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u4 Z1831 4),Z3102,(R Z5954 u71 71)⟩,⟨(R (R Z462 u14 14) u42 42),(R u106 (R Z2184 u74 74) 106),Z3505,(R Z6262 u77 77)⟩,⟨(R u4 Z976 4),Z2602,(R Z4242 u23 23),Z6602⟩,⟨(R Z1311 u30 30),(R u120 Z2905 120),(R (R (R Z5278 u23 23) u48 48) u112 112),(R Z1311 u30 30)⟩⟩,⟨⟨(R u68 Z168 68),(R u53 Z1879 53),Z3206,(R Z6028 u64 64)⟩,⟨(R u4 Z564 4),Z2238,Z3675,Z6342⟩,⟨(R u68 Z1013 68),(R u120 Z2703 120),(R (R Z4649 u48 48) u112 112),Z6666⟩,⟨(R (R Z1441 u91 91) u96 96),(R u121 Z2935 121),(R Z5389 u63 63),(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R u32 Z1623 32),(R u121 (R u106 Z2978 106) 121),(R (R Z5687 u48 48) u112 112)⟩,⟨(R u78 Z274 78),Z1982,Z3359,(R Z6122 u74 74)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z2356,Z3830,Z6430⟩,⟨Z1125,(R u53 Z2760 53),(R Z4949 u15 15),Z7515⟩⟩,⟨⟨(R u65 Z34 65),Z1797,Z3052,(R (R Z5817 u48 48) u112 112)⟩,⟨(R u68 Z372 68),(R Z2078 u112 112),Z3424,Z6206⟩,⟨Z901,(R Z2449 u112 112),Z3879,Z6514⟩,⟨(R Z1229 u96 96),(R u120 (R u117 Z2836 117) 120),(R (R Z5165 u48 48) u112 112),(R Z1229 u96 96)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u4 Z1837 4),(R u121 (R u117 Z3136 117) 121),Z5970⟩,⟨(R Z515 u15 15),(R u106 (R Z2188 u74 74) 106),Z3568,(R Z6282 u77 77)⟩,⟨(R u4 Z984 4),Z2623,Z4292,Z6622⟩,⟨(R Z1337 u74 74),(R u120 Z2909 120),(R (R (R Z5295 u23 23) u48 48) u112 112),(R Z1337 u74 74)⟩⟩,⟨⟨(R u68 Z173 68),(R u117 Z1909 117),Z3258,(R Z6042 u71 71)⟩,⟨(R u68 Z589 68),Z2252,Z3719,Z6354⟩,⟨(R u117 Z1053 117),(R u53 Z2722 53),(R (R Z4656 u48 48) u112 112),Z6682⟩,⟨(R Z1446 u96 96),(R u121 Z2939 121),(R (R Z5401 u48 48) u112 112),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u65 Z1700 65),(R u121 (R u106 Z2982 106) 121),(R Z5697 u63 63)⟩,⟨(R (R Z307 u15 15) u23 23),Z2008,Z3380,(R Z6142 u74 74)⟩,⟨(R u65 Z840 65),(R u106 (R u78 Z2392 78) 106),Z3854,Z6450⟩,⟨(R Z1177 u95 95),(R u120 (R u117 Z2781 117) 120),(R (R (R Z5039 u15 15) u48 48) u112 112),Z7713⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z1815,(R Z3078 u64 64),(R (R Z5841 u48 48) u112 112)⟩,⟨(R u68 Z379 68),(R u121 (R u106 Z2112 106) 121),Z3469,Z6226⟩,⟨Z915,(R u121 (R u117 Z2544 117) 121),(R Z4122 u23 23),(R Z6538 u30 30)⟩,⟨(R u121 Z1268 121),(R u117 Z2847 117),Z5190,(R u121 Z1268 121)⟩⟩,⟨⟨(R u68 Z160 68),(R u68 Z1853 68),Z3158,Z5986⟩,⟨Z546,Z2198,Z3619,Z6306⟩,⟨(R u4 Z990 4),Z2665,(R Z4404 u29 29),Z6634⟩,⟨(R u27 Z1349 27),(R u57 Z2921 57),(R (R Z5339 u29 29) u63 63),(R u27 Z1349 27)⟩⟩,⟨⟨(R u1 Z180 1),Z1924,(R u120 Z3292 120),(R Z6058 u71 71)⟩,⟨(R u78 Z692 78),(R u106 Z2271 106),Z3730,Z6374⟩,⟨(R u117 Z1064 117),(R u117 Z2741 117),(R (R (R Z4669 u48 48) u63 63) u112 112),(R Z6710 u64 64)⟩,⟨(R Z1498 u77 77),(R u121 Z2944 121),(R Z5416 u63 63),(R Z1498 u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u106 Z1749 106),(R u57 Z3013 57),Z5738⟩,⟨(R u4 Z341 4),(R Z2029 u71 71),Z3386,(R Z6162 u74 74)⟩,⟨Z859,Z2412,Z3861,Z6470⟩,⟨(R (R Z1181 u71 71) u95 95),(R u117 Z2786 117),(R (R Z5081 u48 48) u112 112),(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u4 Z1822 4),Z3098,(R (R (R Z5851 u48 48) u63 63) u112 112)⟩,⟨(R u1 Z395 1),(R u121 Z2126 121),Z3475,(R Z6238 u77 77)⟩,⟨Z966,Z2576,(R (R Z4198 u23 23) u29 29),(R Z6554 u30 30)⟩,⟨(R u121 Z1280 121),(R u120 Z2901 120),(R (R (R Z5251 u23 23) u48 48) u112 112),(R u121 Z1280 121)⟩⟩,⟨⟨(R u68 Z164 68),(R u68 Z1860 68),(R (R Z3182 u30 30) u64 64),Z6006⟩,⟨(R u4 Z557 4),Z2222,Z3644,Z6326⟩,⟨(R u68 Z1006 68),(R Z2689 u56 56),(R (R Z4526 u48 48) u112 112),(R Z6650 u64 64)⟩,⟨(R u27 Z1398 27),(R u121 Z2931 121),(R (R Z5366 u48 48) u112 112),(R u27 Z1398 27)⟩⟩,⟨⟨(R Z249 u14 14),Z1961,Z3323,(R Z6078 u71 71)⟩,⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R Z2293 u112 112),Z3756,(R Z6398 u64 64)⟩,⟨Z1070,(R u117 Z2745 117),(R Z4689 u63 63),(R Z6935 u71 71)⟩,⟨(R u78 Z1536 78),(R u57 Z2948 57),(R (R (R Z5559 u29 29) u48 48) u112 112),(R u78 Z1536 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u32 (R u31 Z1611 31) 32),(R u121 Z2974 121),(R (R (R (R Z5571 u29 29) u48 48) u63 63) u112 112)⟩,⟨(R u78 Z263 78),Z1974,Z3353,(R (R Z6106 u74 74) u77 77)⟩,⟨(R (R (R Z755 u71 71) u77 77) u95 95),(R Z2346 u77 77),Z3799,Z6418⟩,⟨Z1114,(R u117 Z2751 117),(R (R (R Z4914 u15 15) u48 48) u112 112),Z7438⟩⟩,⟨⟨(R u65 Z29 65),Z1787,(R u121 Z3028 121),(R (R Z5800 u48 48) u112 112)⟩,⟨(R u4 Z352 4),(R (R Z2056 u48 48) u56 56),Z3415,Z6182⟩,⟨Z885,Z2446,Z3876,Z6502⟩,⟨(R u120 Z1218 120),(R u120 (R u117 Z2833 117) 120),(R (R Z5141 u48 48) u112 112),(R u120 Z1218 120)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u4 Z1833 4),Z3105,(R Z5958 u74 74)⟩,⟨(R Z464 u42 42),(R u106 (R Z2185 u74 74) 106),Z3531,(R Z6266 u77 77)⟩,⟨(R u4 Z978 4),Z2607,(R Z4246 u23 23),Z6606⟩,⟨(R Z1314 u30 30),(R u120 Z2906 120),(R (R (R Z5285 u23 23) u48 48) u112 112),(R Z1314 u30 30)⟩⟩,⟨⟨(R u68 Z170 68),(R u53 Z1885 53),Z3209,(R (R Z6030 u71 71) u74 74)⟩,⟨(R u68 Z577 68),Z2239,Z3689,(R Z6346 u64 64)⟩,⟨(R u68 Z1015 68),(R u120 Z2709 120),(R (R Z4650 u48 48) u112 112),(R Z6670 u64 64)⟩,⟨(R (R Z1442 u91 91) u96 96),(R u121 Z2936 121),(R (R Z5390 u48 48) u112 112),(R (R Z1442 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u121 Z2979 121),(R (R Z5690 u48 48) u112 112)⟩,⟨Z277,Z1984,Z3373,(R Z6126 u74 74)⟩,⟨(R u78 Z785 78),(R u106 Z2379 106),Z3833,Z6442⟩,⟨Z1126,(R u53 Z2761 53),(R (R Z4951 u15 15) u63 63),(R Z7521 u64 64)⟩⟩,⟨⟨Z35,Z1803,Z3072,(R (R Z5820 u48 48) u112 112)⟩,⟨(R u68 Z373 68),(R u57 Z2095 57),Z3427,Z6210⟩,⟨Z911,(R u57 (R u53 Z2512 53) 57),Z3881,Z6526⟩,⟨Z1235,(R u117 Z2843 117),(R (R Z5172 u48 48) u112 112),Z1235⟩⟩,⟨⟨(R u4 Z152 4),(R u4 Z1838 4),(R u121 (R u117 Z3142 117) 121),Z5974⟩,⟨Z532,Z2189,Z3570,(R Z6286 u77 77)⟩,⟨(R u4 Z986 4),Z2639,Z4296,(R Z6626 u64 64)⟩,⟨(R Z1338 u74 74),(R u120 Z2910 120),(R (R (R Z5296 u23 23) u48 48) u112 112),(R Z1338 u74 74)⟩⟩,⟨⟨(R u68 Z174 68),(R u117 Z1913 117),(R Z3259 u95 95),(R Z6046 u71 71)⟩,⟨(R u68 Z590 68),(R (R Z2264 u42 42) u48 48),Z3726,Z6358⟩,⟨(R u117 Z1056 117),(R u53 Z2736 53),(R (R Z4662 u48 48) u112 112),(R Z6688 u64 64)⟩,⟨(R Z1495 u95 95),(R u121 Z2940 121),(R (R (R Z5402 u48 48) u63 63) u112 112),(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1712,(R u57 Z3001 57),(R (R Z5718 u48 48) u112 112)⟩,⟨(R u4 Z335 4),Z2024,Z3382,(R Z6146 u74 74)⟩,⟨(R u65 Z843 65),(R u106 (R u78 Z2393 78) 106),Z3858,(R Z6454 u30 30)⟩,⟨(R Z1178 u71 71),(R u120 (R u117 Z2782 117) 120),(R (R (R Z5040 u15 15) u48 48) u112 112),(R Z7717 u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),Z1816,Z3095,(R (R (R Z5842 u48 48) u63 63) u112 112)⟩,⟨Z387,(R u121 (R u106 Z2115 106) 121),Z3470,(R Z6230 u64 64)⟩,⟨Z917,(R u121 (R u117 Z2550 117) 121),(R (R Z4162 u48 48) u112 112),(R Z6542 u30 30)⟩,⟨(R u121 Z1270 121),(R u117 Z2848 117),(R (R (R Z5201 u23 23) u48 48) u112 112),(R u121 Z1270 121)⟩⟩,⟨⟨(R u68 Z161 68),(R u68 Z1854 68),(R Z3179 u64 64),(R Z5990 u30 30)⟩,⟨(R u4 Z548 4),Z2207,Z3620,(R Z6310 u30 30)⟩,⟨(R u68 Z999 68),Z2666,(R (R Z4418 u29 29) u63 63),Z6638⟩,⟨(R u27 Z1365 27),(R u57 Z2922 57),(R (R Z5356 u48 48) u112 112),(R u27 Z1365 27)⟩⟩,⟨⟨(R u1 Z186 1),Z1935,(R u120 Z3295 120),(R (R Z6062 u30 30) u71 71)⟩,⟨(R u78 Z693 78),(R u106 Z2272 106),Z3733,Z6378⟩,⟨(R u117 Z1065 117),(R u117 Z2742 117),(R (R (R Z4670 u48 48) u63 63) u112 112),(R Z6712 u64 64)⟩,⟨(R (R Z1499 u77 77) u95 95),(R u121 Z2945 121),(R (R (R Z5525 u29 29) u48 48) u112 112),(R (R Z1499 u77 77) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u106 Z1755 106),(R u57 (R u27 Z3014 27) 57),Z5745⟩,⟨(R u4 Z345 4),Z2030,Z3388,(R (R Z6166 u64 64) u74 74)⟩,⟨Z864,Z2439,Z3866,Z6486⟩,⟨Z1182,(R u117 Z2787 117),Z5086,Z1182⟩⟩,⟨⟨Z88,(R u4 Z1825 4),Z3099,(R (R (R Z5852 u48 48) u63 63) u112 112)⟩,⟨(R u1 Z396 1),(R u121 Z2128 121),Z3489,(R Z6242 u77 77)⟩,⟨(R Z967 u91 91),Z2581,(R (R (R Z4228 u23 23) u48 48) u112 112),(R Z6562 u30 30)⟩,⟨Z1288,(R u120 Z2902 120),(R Z5259 u23 23),Z1288⟩⟩,⟨⟨(R u68 Z165 68),(R u68 Z1862 68),(R Z3183 u30 30),Z6018⟩,⟨(R u4 Z560 4),Z2224,Z3645,Z6330⟩,⟨(R u68 Z1008 68),(R Z2691 u56 56),(R (R Z4594 u48 48) u112 112),(R Z6652 u64 64)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R u121 Z2932 121),Z5368,(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨(R Z250 u14 14),Z1963,Z3331,(R Z6094 u71 71)⟩,⟨(R u78 (R (R Z700 u74 74) u77 77) 78),Z2316,Z3778,(R Z6400 u64 64)⟩,⟨Z1076,(R u117 Z2747 117),(R Z4690 u63 63),(R (R Z6991 u64 64) u71 71)⟩,⟨(R u78 Z1543 78),(R u57 Z2950 57),(R (R (R Z5566 u29 29) u48 48) u112 112),(R u78 Z1543 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13783 ok13783)
