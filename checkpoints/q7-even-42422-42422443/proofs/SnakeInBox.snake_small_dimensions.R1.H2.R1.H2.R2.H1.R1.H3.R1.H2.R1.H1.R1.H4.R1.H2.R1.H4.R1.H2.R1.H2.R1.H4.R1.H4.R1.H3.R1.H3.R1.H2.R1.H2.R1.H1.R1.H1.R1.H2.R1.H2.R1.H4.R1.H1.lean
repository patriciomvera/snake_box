import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s31638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 11879653543) (lf 119860592590926) (lf 11879653543) (lf 11879653543)) (node (lf 14027399367) (lf 140752723279892) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 990906277968871456) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (node (lf 401425) (lf 8855419034664868462636) (lf 401425) (lf 401425)) (node (lf 122609573945487) (lf 1022418282294476848) (lf 122609573945487) (lf 122609573945487)) (node (lf 9445818464107209818288) (lf 1153040263674527792) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161191059) (lf 1080958477629521964) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9372026955618059157562) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621060246) (lf 1044959922079203408) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2089211) (lf 999920077514719312) (lf 2089211) (lf 2089211))) (node (node (lf 12684894357) (lf 1144034161180262490) (lf 12684894357) (lf 12684894357)) (node (lf 4228358201) (lf 9372026973210245202010) (lf 4228358201) (lf 4228358201)) (node (lf 128108474179749) (lf 8560009907512451268628) (lf 128108474179749) (lf 128108474179749)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 131956025983066) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 1022420479841370138) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 1153018272636338212) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959840803) (lf 8855274924974350483510) (lf 3959840803) (lf 3959840803)) (node (lf 7583965257) (lf 1022424879901212728) (lf 7583965257) (lf 7583965257)) (node (lf 2007267) (lf 8191291218610912624696) (lf 2007267) (lf 2007267))) (node (node (lf 1252030384833748998) (lf 1135007170716205110) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 1531963) (lf 1026932873280389196) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1153009474932572172) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9445872513899808129212)) (node (node (lf 270353) (lf 138547525812344) (lf 270353) (lf 270353)) (node (lf 5033730115) (lf 1144040757646000230) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1153018271696814102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195163))) (node (node (node (lf 122887) (lf 3473761) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 16912449656) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 1022421579755667488) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909415) (lf 7674701309857208188966) (lf 909415) (lf 909415))) (node (node (lf 113259295359110) (lf 12483338298) (lf 113259295359110) (lf 113259295359110)) (node (lf 12685090965) (lf 981884782378696758) (lf 12685090965) (lf 12685090965)) (node (lf 6107586627) (lf 1022435875286089788) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 999920076172542012) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 927853682484691020) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 8855473096552094679118) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1153002877996924942) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230)) (node (node (lf 11611185315) (lf 139649520484396) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115943860034904068) (lf 1022421578413490188) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751456828358694338600) (lf 7969849208440028119066) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359023))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 8486421102795223040044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 124809335046180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 8560136023695180660784) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 8043708259921224646714) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352151) (lf 140752723623998) (lf 14564352151) (lf 14564352151)) (node (lf 2023655) (lf 1153043563148984382) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 119855827861588) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1144039658134208596) (lf 1564735) (lf 1564735)) (node (lf 193520355377184) (lf 1153029266276384782) (lf 193520355377184) (lf 193520355377184)) (lf 3547567)) (node (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165251) (lf 140754333843470) (lf 13893165251) (lf 13893165251)) (node (lf 909411) (lf 7231970441589584003104) (lf 909411) (lf 909411)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 13825409102) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 846759199962005526) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 990910676015448096) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 7583703085) (lf 9371972904725949218860) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 1022424879364341808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958563) (lf 1153043562209460272) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 1144008872412823596) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8486430127586663841868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1022439175700070488) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 1153043564356943952) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832607393) (lf 125353252028516) (lf 14832607393) (lf 14832607393)) (node (lf 4228325409) (lf 1035953266674679908) (lf 4228325409) (lf 4228325409)) (node (lf 8707908163813707907236) (lf 1153025968144105492) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 126459138850916) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1022431474957811738) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1153030367264423972) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 1466531) (lf 8043699250522946633782) (lf 1466531) (lf 1466531)) (node (lf 132505178595529) (lf 138003474743352) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023635) (lf 1153043562746331192) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 918836587625283642) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1080976068808933452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350171) (lf 7969786150348663422988) (lf 122610379350171) (lf 122610379350171)) (lf 14093884496544902529086)) (node (node (lf 11208532131) (lf 1144052852877934716) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1144052852273938552) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7969849206241004863510) (lf 1908841) (lf 1908841)) (lf 3178789))) (node (node (node (lf 1171591) (lf 3424613) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 819749695819005996) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 1022435873407041568) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194343) (lf 140752253665318) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 13825064967) (lf 3288473615) (lf 3288473615)) (node (lf 12684927125) (lf 9371972910223507357750) (lf 12684927125) (lf 12684927125)) (node (lf 1728659) (lf 1022439173821022268) (lf 1728659) (lf 1728659)) (node (lf 2072821) (lf 1153029269497610302) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 1080976069815566412) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 9372026966613175435342) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451407) (lf 1153009475066789902) (lf 69825364451407) (lf 69825364451407)) (lf 141304291885296)) (node (node (lf 15369347237) (lf 12214501430) (lf 15369347237) (lf 15369347237)) (node (lf 1026930679425286276) (lf 1022435872064864268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 1153012774809681952) (lf 132506789404841) (lf 132506789404841)) (lf 3359031))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 4228259855) (lf 8043708252224643252268) (lf 4228259855) (lf 4228259855)) (node (lf 52232238784583) (lf 1022413883576811558) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419363505) (lf 1153025970023153712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027071633) (lf 16912449541) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730988573316399126) (lf 1026922976333430842) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667271) (lf 124809335308356) (lf 16577667271) (lf 16577667271)) (node (lf 66527500640313) (lf 8560226106682844512324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981886983751221386) (lf 131950455947348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 516151) (lf 1144040757645852756) (lf 516151) (lf 516151)) (node (lf 811075) (lf 1153040261392826382) (lf 811075) (lf 811075)) (lf 3227913)) (node (node (lf 1384489) (lf 138550948364346) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022413882368851988) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 990895282852429856) (lf 811051) (lf 811051)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 15301640276) (lf 15637881001) (lf 15637881001)) (node (lf 15638143177) (lf 124809334931478) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 999920074293493792) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 97318323159184) (lf 9372026947921477763116) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092016033906830) (lf 124809335144496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974931) (lf 8191201146618365050936) (lf 974931) (lf 974931))) (node (node (lf 1243006692703223812) (lf 918834384642424839) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3825655849) (lf 1035940071327039564) (lf 3825655849) (lf 3825655849)) (node (lf 66526426865689) (lf 127558584336488) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050675347516) (lf 140752254074968) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832607373) (lf 1144039658738401380) (lf 14832607373) (lf 14832607373)) (node (lf 4094042145) (lf 9298240002412830916708) (lf 4094042145) (lf 4094042145)) (node (lf 57731273252903) (lf 5903651740395191353366) (lf 57731273252903) (lf 57731273252903)) (lf 3326229))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 24741897609229) (lf 139653278580836) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1044959918455324698) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 7674638259462424887334) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758734477) (lf 94566925828103) (lf 13758734477) (lf 13758734477)) (node (lf 12282388627) (lf 8855364996966898057270) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118984) (lf 1022421581634715708) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 1153030368875036732) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 1026922978682372154) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276715) (lf 113257751412814) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 990896381021896716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358953183)) (node (node (lf 8338730055520019054755) (lf 113261241024556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1022401787203895308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 1153035863883120662) (lf 66528037642343) (lf 66528037642343)) (lf 3309861))) (node (node (node (lf 204807) (lf 3424615) (lf 204807) (lf 204807)) (node (lf 130304007577741) (lf 837764094328520748) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 140752723378208) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 8191183127821809025072) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 14630469637) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675520901268) (lf 1144014369366933558) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 48933972254741) (lf 140752723607612) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 8191291221909447508030) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 113258758045774) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 1026940568519524436) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 1153018271159943182) (lf 17114587343) (lf 17114587343)) (lf 17249042672)) (node (node (lf 3691307043) (lf 131953610063926) (lf 3691307043) (lf 3691307043)) (node (lf 56630151028807) (lf 140752723214348) (lf 56630151028807) (lf 56630151028807)) (node (lf 8855486620552901755048) (lf 8191147090228696973344) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277113))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 7449403407) (lf 927836089292013612) (lf 7449403407) (lf 7449403407)) (node (lf 43435743043599) (lf 1022421580158320678) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 7969930285327948841008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1144016568389894202) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005335) (lf 1022431477910601798) (lf 14967005335) (lf 14967005335)) (node (lf 113643491687329514818043960) (lf 7969930297422576746566) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832378011) (lf 139646433132549) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 138546787582036) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 1153049057485979662) (lf 1859779) (lf 1859779)) (lf 3178765)) (node (node (lf 7046766631) (lf 119860458373196) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 1022421578950361108) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7305793446681575456800) (lf 1941731) (lf 1941731)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 16912449620) (lf 352291) (lf 352291)) (node (lf 6107537483) (lf 1022407285701640218) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 1153049058693939232) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 131953274978448) (lf 7600896327959819272246) (lf 131953274978448) (lf 131953274978448)) (node (lf 7583965263) (lf 140754334122032) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 990896383974686776) (lf 679987) (lf 679987))) (node (node (lf 1253525) (lf 981884783385329718) (lf 1253525) (lf 1253525)) (node (lf 11511308765289750265880) (lf 8412697194487219961932) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 140753059471464) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 990895282450497676) (lf 1144040757645852677) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1441185969645944864) (lf 9372081021903331885156) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 131407277777063) (lf 7969714098252183502870) (lf 131407277777063) (lf 131407277777063)) (lf 3277079))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 139653412798566) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 1022413883174158368) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 7674674288259443916838) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 11543830572) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416606357) (lf 1135007169977679926) (lf 12416606357) (lf 12416606357)) (node (lf 1080978823225868432) (lf 1022425979681292348) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007157) (lf 1153035866433257532) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1135009369739460666) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 9298140911126400680014) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 1153035863212032012) (lf 14832853197) (lf 14832853197)) (lf 140204310257855)) (node (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1022413881831981068) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 6936696432321592819738) (lf 66527500738633) (lf 66527500738633)) (lf 3326247))) (node (node (node (lf 335897) (lf 3260777) (lf 335897) (lf 335897)) (node (lf 8707709976289488486564) (lf 7600977387255553949740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 1022420480512458788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992464) (lf 7305757426680649449520) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 15301910628) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 8412634134196832010298) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 1022435875420307518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 8191327250706466537534) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270046982567772170) (lf 113258758340686) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548461) (lf 1035953265466703956) (lf 1548461) (lf 1548461)) (node (lf 6376005665) (lf 1153024868229808142) (lf 6376005665) (lf 6376005665)) (lf 3260675)) (node (node (lf 127004935774371) (lf 112162668904506) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027736546106405347334) (lf 1022424877082640398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 909421) (lf 7969822190140798730272) (lf 909421) (lf 909421)) (lf 3391803))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288703017) (lf 1135001672419541036) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 1022435873809694758) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419117745) (lf 1153035865627951152) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3422773267) (lf 94563637493765) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841239) (lf 9371927876426256826426) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 140752723689542) (lf 16577716375) (lf 16577716375)) (node (lf 1040507) (lf 140752253927494) (lf 1040507) (lf 1040507))) (node (node (lf 12684845197) (lf 1026940570734198874) (lf 12684845197) (lf 12684845197)) (node (lf 12819316918) (lf 8855464095949909688410) (lf 12819316918) (lf 12819316918)) (node (lf 57731139018789) (lf 6051252713483388846100) (lf 57731139018789) (lf 57731139018789)) (lf 3293453)) (node (node (lf 3825606697) (lf 13691191372) (lf 3825606697) (lf 3825606697)) (node (lf 5973352521) (lf 1022435872601735188) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 7674737335355692335136) (lf 1958091) (lf 1958091)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 125358150811726) (lf 12416524455) (lf 12416524455)) (node (lf 14564270279) (lf 1022401787874983958) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 8191291205416773091360) (lf 2056363) (lf 2056363))) (node (node (lf 5033385995) (lf 3408249) (lf 5033385995) (lf 5033385995)) (node (lf 925745) (lf 981879284820557868) (lf 925745) (lf 925745)) (node (lf 122609439695047) (lf 846773493613166640) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464106941382832) (lf 999920075367235632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403111059) (lf 94566926450732) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1144016568390189114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 140752723771472) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2056411) (lf 1044956073788506192) (lf 2056411) (lf 2056411))) (node (node (lf 14832378005) (lf 1035953267681312868) (lf 14832378005) (lf 14832378005)) (node (lf 4228358193) (lf 1144034160576233562) (lf 4228358193) (lf 4228358193)) (node (lf 134705543946405) (lf 1153009475469443092) (lf 134705543946405) (lf 134705543946405)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 14630715482) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 1022421579353014298) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 7969840206738331500580) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959840787) (lf 837769594302578742) (lf 3959840787) (lf 3959840787)) (node (lf 7583965201) (lf 1022431476971077688) (lf 7583965201) (lf 7583965201)) (node (lf 2007251) (lf 1153035866164822072) (lf 2007251) (lf 2007251))) (node (node (lf 12282175639) (lf 1144014369836744758) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399003) (lf 8855473095452583051340) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844702937114) (lf 7969732107153134878732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 9335178535360133824700)) (node (node (lf 10805772432) (lf 139646903238776) (lf 10805772432) (lf 10805772432)) (node (lf 5570601027) (lf 9372081023002843512934) (lf 5570601027) (lf 5570601027)) (node (lf 8781695141208057757862) (lf 7674674279463350894614) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244315))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 17046683768) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 1022424878290599968) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 1153025969352065062) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (node (lf 12416491669) (lf 9371927874227233570870) (lf 12416491669) (lf 12416491669)) (node (lf 6107586579) (lf 120958896332860) (lf 6107586579) (lf 6107586579)) (node (lf 8389566549) (lf 140752253845564) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 112159246417996) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 9298194954321929224270) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 1153003977508569102) (lf 6376087631) (lf 6376087631)) (lf 9408965512754617893054)) (node (node (lf 15369281699) (lf 102266795671606) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 1022424876948422668) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 1153025968546758682) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408175))) (node (node (node (lf 1384583) (lf 3441003) (lf 1384583) (lf 1384583)) (node (lf 3288686607) (lf 8855355984270085161004) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898083468) (lf 1022439172210409508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 1153024870511509552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 983045) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 8412643141396086767674) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967054535) (lf 1022425980218163268) (lf 14967054535) (lf 14967054535)) (node (lf 16577781943) (lf 1153049060707205182) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 125351037140997) (lf 14698111115) (lf 14698111115)) (node (lf 4228341815) (lf 1080990361923141716) (lf 4228341815) (lf 4228341815)) (node (lf 193519952724000) (lf 1153030365788028942) (lf 193519952724000) (lf 193519952724000)) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 126456320278586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777987) (lf 1022399588717477908) (lf 15503777987) (lf 15503777987)) (node (lf 909387) (lf 7305757417884556427296) (lf 909387) (lf 909387)) (lf 3309885)))) (node (node (node (node (lf 548875) (lf 3440973) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 138552290541646) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1022420479572934678) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 8191327234213792120864) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 1035922480349102124) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 1022431476434206768) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 1153049059767681072) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 837769595174993974) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 927853681478058060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1044959922616074328) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347516) (lf 1153049061915164752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684796045) (lf 125352379449351) (lf 12684796045) (lf 12684796045)) (node (lf 4228259873) (lf 9298194966416557129828) (lf 4228259873) (lf 4228259873)) (node (lf 9003056068993060733092) (lf 1153035863748902932) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 131956697071716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198019) (lf 1022435873004388378) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 1153035864822644772) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466515) (lf 8412634131997808754742) (lf 1466515) (lf 1466515)) (node (lf 132505178595473) (lf 1044959920468590648) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023603) (lf 8191210156016643063868) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 102263641767994) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 9372026965513663807564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 1153018271025725452) (lf 121510733373595) (lf 121510733373595)) (lf 14093884496544902398014)) (node (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 138001326563388) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1153025968278323222) (lf 62129454243941) (lf 62129454243941)) (lf 3195173))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 124809335013408) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 1153043561538371622) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 16443023509) (lf 8855473083357955145782) (lf 16443023509) (lf 16443023509)) (node (lf 14698569923) (lf 1044938474623098940) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 1153030369009254462) (lf 2007269) (lf 2007269))) (node (node (lf 14563877013) (lf 112159246712908) (lf 14563877013) (lf 14563877013)) (node (lf 1423205656064114732) (lf 1135020364117508174) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 14967070927) (lf 1153011674090078222) (lf 14967070927) (lf 14967070927)) (lf 17249059068)) (node (node (lf 8412490009117514285188) (lf 119858981978166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 124809334849548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 7674638256163890004000) (lf 132506789388457) (lf 132506789388457)) (lf 3408183))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 2886000655) (lf 8412643133699505373228) (lf 2886000655) (lf 2886000655)) (node (lf 44535523106831) (lf 1022418281623388198) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 1153029268558086192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 1080966172667183162) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564253847) (lf 1022439174357893188) (lf 14564253847) (lf 14564253847)) (node (lf 13872496543863466164312) (lf 8560262135479863541828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797013) (lf 9060679764) (lf 10805797013) (lf 10805797013)) (node (lf 8523341879) (lf 131949449314388) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 999920073085534222) (lf 811043) (lf 811043)) (lf 3260681)) (node (node (lf 2751782949) (lf 139650460008506) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022418280415428628) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 8191201133424225517600) (lf 614443) (lf 614443)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 15435874388) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1044959918186889238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 1044956070567280672) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 131953275011240) (lf 1144008871808794668) (lf 131953275011240) (lf 131953275011240)) (node (lf 1712209) (lf 1044959919931719728) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1153024871048380472) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 918834388602028086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639543) (lf 112158239785036) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 17181728988) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719069) (lf 1153043564893814872) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 846764701211852940) (lf 1080990363466727526) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 3825606689) (lf 9372026978707803340900) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798918) (lf 7010483406417541988374) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162391))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 131956831289446) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 140752723329050) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 990888686185218086) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 125353386082309) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 9371873831031705026614) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 882808887701962812) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 7969930291925018607676) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 1080966174076698682) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 1144027563506171982) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 1153025967607234572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304358953151)) (node (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1022405085738827788) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 1153040261929697302) (lf 66527500755017) (lf 66527500755017)) (lf 3162407))) (node (node (node (lf 598023) (lf 3457383) (lf 598023) (lf 598023)) (node (lf 130303739076749) (lf 8412553061706957799468) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 1022408385884373028) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 8560118009296671146032) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 14630821978) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476094877844) (lf 9372080996614564446262) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327403610133) (lf 140754334220348) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147447) (lf 8560226103384309628990) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 981897977524863054) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1035947767908483156) (lf 12685107373) (lf 12685107373)) (node (lf 139652943790286) (lf 7010591488410552565774) (lf 139652943790286) (lf 139652943790286)) (lf 3162371)) (node (node (lf 56628540137507) (lf 12214796342) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027628456416746422278) (lf 1022405085873045518) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1049465172316979368) (lf 8560081971703559094304) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309881))) (node (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 11142328850567661961254) (lf 981879282807242796) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 52232104501263) (lf 1022424878693253158) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419314385) (lf 990906279042613296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 17046757502) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 8412697184591615311930) (lf 135802505339063) (lf 135802505339063)) (node (lf 14161600663) (lf 1022435875957178438) (lf 14161600663) (lf 14161600663)) (node (lf 13872496543862660726840) (lf 1153035867104346182) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094669) (lf 139646903238740) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 139646433427540) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 5903633724897170210836) (lf 1859747) (lf 1859747)) (lf 3195149)) (node (node (lf 3288670245) (lf 125358016593996) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1022424877485293588) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7674728328156437577760) (lf 1941707) (lf 1941707)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 483371) (lf 17046683732) (lf 483371) (lf 483371)) (node (lf 5302214723) (lf 1022413882771505178) (lf 5302214723) (lf 5302214723)) (node (lf 8389500973) (lf 1153012775078117412) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080961228892078224) (lf 837769591886659638) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5436465169) (lf 846777891659677752) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395718072385586) (lf 1153025970560024632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 981896877006602316) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 6936615359831718608908) (lf 52232909905947) (lf 52232909905947)) (lf 9445872513900345131228)) (node (node (lf 990895282853150860) (lf 1144040758115811430) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1441185969377509408) (lf 9298240003512342544486) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 128108608413863) (lf 8191075027137100775446) (lf 128108608413863) (lf 128108608413863)) (lf 3293463))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 16107110512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 1022418281220735008) (lf 44535388872717) (lf 44535388872717)) (node (lf 925807) (lf 8560118003799113007142) (lf 925807) (lf 925807))) (node (node (lf 79174434898054) (lf 12214255621) (lf 79174434898054) (lf 79174434898054)) (node (lf 12685041813) (lf 1144014369366638646) (lf 12685041813) (lf 12685041813)) (node (lf 1728595) (lf 936852083230507068) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 990910677894496316) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 1144016568389681157) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 8855464089352839921742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 990910674673270796) (lf 16980353243) (lf 16980353243)) (lf 140203773386943)) (node (node (lf 10773348921001831055364) (lf 131952938975276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926090784102505085681668) (lf 1022418279878557708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 1153018271965249562) (lf 66527500738601) (lf 66527500738601)) (lf 3375405))) (node (node (node (lf 598057) (lf 3309929) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 918828887621337132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 1022424878559035428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 7674692308155511570480) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 15301927012) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 8855355991966666555450) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486509076) (lf 138003474792510) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 1153040264614051902) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064574753816586) (lf 1135020364855738446) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091053) (lf 1080989262411497556) (lf 16980091053) (lf 16980091053)) (node (lf 5973352481) (lf 7674701296663068655630) (lf 5973352481) (lf 5973352481)) (lf 3416479)) (node (node (lf 127005875314855) (lf 113262180548666) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106338197510) (lf 1022431474152505358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893027) (lf 990893083829141536) (lf 893027) (lf 893027)) (lf 3440955))) (node (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (node (lf 401453) (lf 1144008871808499756) (lf 401453) (lf 401453)) (node (lf 122609573945547) (lf 124809335062566) (lf 122609573945547) (lf 122609573945547)) (node (lf 9445818464107210014928) (lf 990910677089189936) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10134659219) (lf 1026915281966759980) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8855464078357723643962) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577519767) (lf 1022435876628267088) (lf 16577519767) (lf 16577519767)) (node (lf 1007707) (lf 990910679236673616) (lf 1007707) (lf 1007707))) (node (node (lf 14832328845) (lf 1026940570868416602) (lf 14832328845) (lf 14832328845)) (node (lf 139650796044470) (lf 1026940569861783642) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 7674566191972782178324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326221)) (node (node (lf 7046832169) (lf 138552156323916) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 124809334915092) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 8560181050895361425440) (lf 1958059) (lf 1958059)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 126457662455886) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1022405086409916438) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 8560226086891635212320) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 9371927868729675431980) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 1022420481317765168) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818463007429755056) (lf 140752253747248) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013723795) (lf 1144008871808172037) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9372080998813587701818) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568620961942) (lf 124809335472216) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2056379) (lf 140752254009424) (lf 2056379) (lf 2056379))) (node (node (lf 12684894349) (lf 1080989262411497479) (lf 12684894349) (lf 12684894349)) (node (lf 4228358177) (lf 9372081016405773746266) (lf 4228358177) (lf 4228358177)) (node (lf 9003074085041039229124) (lf 1153018271562596372) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 138553095848026) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 1022424877887946778) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 1153024869706203172) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 1499315) (lf 9371783759039157452854) (lf 1499315) (lf 1499315)) (node (lf 101553901283135817486237712) (lf 1022435875017654328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 8191327247407931654200) (lf 2007219) (lf 2007219))) (node (node (lf 12282159251) (lf 1144014369366392839) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1035940072535146572) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696388194831515674) (lf 1153011673955860492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2089087)) (node (node (lf 1335331) (lf 139647037456504) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1135039055815180400) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 1153024868766679062) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277083))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 139654889193596) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 1022425977802244128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040495) (lf 1153030367398641702) (lf 1040495) (lf 1040495))) (node (node (lf 1140973581) (lf 13691314252) (lf 1140973581) (lf 1140973581)) (node (lf 16443187365) (lf 8855464076158700388406) (lf 16443187365) (lf 16443187365)) (node (lf 1794259) (lf 124809335242812) (lf 1794259) (lf 1794259)) (node (lf 7852564565) (lf 1153043563014766652) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 981896877879017548) (lf 14563877015) (lf 14563877015)) (node (lf 8389107771) (lf 9371981930616901648462) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 1153006176531857422) (lf 8523604059) (lf 8523604059)) (lf 141304359002353)) (node (node (lf 11611218085) (lf 112162400469046) (lf 11611218085) (lf 11611218085)) (node (lf 918844288368394372) (lf 1022425976460066828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404901) (lf 1153035864151556122) (lf 132506789404901) (lf 132506789404901)) (lf 3440943))) (node (node (node (lf 1646727) (lf 3457387) (lf 1646727) (lf 1646727)) (node (lf 4228259879) (lf 918828890037256236) (lf 4228259879) (lf 4228259879)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 990896383437815856) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 983047) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 927843785873408058) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577716441) (lf 1022431477776384068) (lf 16577716441) (lf 16577716441)) (node (lf 2023607) (lf 7969930296323065118788) (lf 2023607) (lf 2023607))) (node (node (lf 14698373275) (lf 125353386082388) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 126451891093588) (lf 516155) (lf 516155)) (node (lf 827491) (lf 8560226076996030562318) (lf 827491) (lf 827491)) (lf 3178761)) (node (node (lf 1035927981128999046) (lf 131953878499386) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15503843527) (lf 1022405086275698708) (lf 15503843527) (lf 15503843527)) (node (lf 909355) (lf 7674692299359418548256) (lf 909355) (lf 909355)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 139651802185806) (lf 12416589993) (lf 12416589993)) (node (lf 14564335817) (lf 1022424877619511318) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 8560262115688654241824) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833321) (lf 9371981911925203976236) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 1022435874480783408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 7674692312553558081592) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 837769595309211702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 981896874993287244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 140752723837016) (lf 8120901717) (lf 8120901717)) (node (lf 1711436586065756220) (lf 999920078051590232) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14832279693) (lf 1135032459483644004) (lf 14832279693) (lf 14832279693)) (node (lf 4094107697) (lf 9371981942711529554020) (lf 4094107697) (lf 4094107697)) (node (lf 9003074083391570215076) (lf 8560262109091584475156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 15301804132) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 124809334964250) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 1153049058962374692) (lf 16980484301) (lf 16980484301))) (node (node (lf 11611021453) (lf 3539327) (lf 11611021453) (lf 11611021453)) (node (lf 12550856883) (lf 8486421108292781178934) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579145) (lf 140752723574840) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 1153025970828460092) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 981886982408585274) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 1144026463994839116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 7969840193544191967244) (lf 122610245001371) (lf 122610245001371)) (lf 14093884496544365527102)) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1022398488668962828) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 1153029266813255702) (lf 66527500755045) (lf 66527500755045)) (lf 3227941))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 8855256905078282829868) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 1022439171941974048) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 7969822198936891752496) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 1089620) (lf 2214731789) (lf 2214731789)) (node (lf 846777896962130068) (lf 9371981917422762115126) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14698569875) (lf 1044959920737026108) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7969930293024530235454) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 1135019265344110668) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 1144027563506466894) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 1153012773601722382) (lf 17114587355) (lf 17114587355)) (lf 141304291885296)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 1022439170599796748) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461640) (lf 7969786161343779700768) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424567))) (node (node (node (lf 1253521) (lf 3441009) (lf 1253521) (lf 1253521)) (node (lf 4228210703) (lf 8486430109994477797420) (lf 4228210703) (lf 4228210703)) (node (lf 61029271347279) (lf 846767996055027750) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507057856721) (lf 990900781484392496) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 102262635135034) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667223) (lf 1044959921273897028) (lf 16577667223) (lf 16577667223)) (node (lf 13872496543863466164280) (lf 1153040265016705092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797005) (lf 138547391594580) (lf 10805797005) (lf 10805797005)) (node (lf 1040447) (lf 1135039055815114836) (lf 1040447) (lf 1040447)) (node (lf 1876195) (lf 140752253468686) (lf 1876195) (lf 1876195)) (lf 3293449)) (node (node (lf 3288670247) (lf 113263388508236) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 846758100450377748) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1153024869437767712) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 368683) (lf 16107044948) (lf 368683) (lf 368683)) (node (lf 1663051) (lf 140752723296278) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 140752253616160) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 1080961228892078224) (lf 9372080991117006307372) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5436465229) (lf 140749300326448) (lf 5436465229) (lf 5436465229)) (node (lf 811091) (lf 7305766438277950718008) (lf 811091) (lf 811091))) (node (node (lf 1243039678253408260) (lf 927841587856785462) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 8120639529) (lf 1135019264605585484) (lf 8120639529) (lf 8120639529)) (node (lf 12691900403601361141784) (lf 1044959923018727518) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304224653533) (lf 140752388325470) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282853200020) (lf 126452897874022) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1441185969646010416) (lf 1135032458745413732) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563847118798886) (lf 7231844335302459260950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211543))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 15436021862) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 1022407286104293408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 8560081975002093977638) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 11543085061) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 981884780365381686) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823360118928) (lf 1022424880169648188) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 990906279847919676) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 102263507845178) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 8412697195586731589710) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1153030365653811212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358887615)) (node (node (lf 55528357404707) (lf 119858310889516) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042021443) (lf 1022407284762116108) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500754985) (lf 1153043560464629782) (lf 66527500754985) (lf 66527500754985)) (lf 3211559))) (node (node (node (lf 204805) (lf 3178857) (lf 204805) (lf 204805)) (node (lf 130304812884109) (lf 837764096744439852) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 1022413883442593828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 1153022671488221232) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 14630469639) (lf 5436088337) (lf 5436088337)) (node (lf 1098981675118133396) (lf 7600977394952135344186) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12544308436063486623812) (lf 1022424880303865918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800679) (lf 1153035866567475262) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 1026933973798649934) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021037) (lf 119854821228628) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376071249) (lf 1153022669206519822) (lf 6376071249) (lf 6376071249)) (lf 3187075)) (node (node (lf 6912663591) (lf 138550679928886) (lf 6912663591) (lf 6912663591)) (node (lf 98531217785703672605851654) (lf 1022408384407977998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110232232) (lf 1153018272367902752) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3326265))) (node (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 11142328850567661961230) (lf 1080958476085788716) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 61028197523471) (lf 1022425978204897318) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419314353) (lf 8191291214212866113584) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 8855419042361449857082) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716423) (lf 124809335324742) (lf 16577716423) (lf 16577716423)) (node (lf 13872496542763149099064) (lf 1153040265150922822) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684845205) (lf 139646433132551) (lf 12684845205) (lf 12684845205)) (node (lf 8523341879) (lf 1144052852273938516) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 3825541157) (lf 126457528238156) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1022425976996937748) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 8191237162221244547104) (lf 1941675) (lf 1941675)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 352267) (lf 125358956118106) (lf 352267) (lf 352267)) (node (lf 6107553867) (lf 1022418280818081818) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 7674638258362913259556) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 1022420481854636088) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 1153030368606601272) (lf 2023669) (lf 2023669))) (node (node (lf 10256632912558071889926) (lf 1080963975053443126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 8486529206778466173004) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1152999579327774732) (lf 52232909840411) (lf 52232909840411)) (lf 9445872513900345131196)) (node (node (lf 1318945) (lf 1144040757645852679) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 9372026979807314968678) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7674593214670058078230) (lf 131407143297191) (lf 131407143297191)) (lf 3326231))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 138554572243056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 846764697520144416) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 7010609516003201613862) (lf 8523735143) (lf 8523735143))) (node (node (lf 927820697673220230) (lf 12214255623) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12013838485) (lf 8412697182392592056374) (lf 12013838485) (lf 12013838485)) (node (lf 6107603027) (lf 1022431477239513148) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 8191327249606954909756) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 1144016568389681159) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 9298185947122674466894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 1153043559793541132) (lf 16980353229) (lf 16980353229)) (lf 9445881521099734106334)) (node (node (lf 95119098552483) (lf 11543707692) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681079912863791333380) (lf 846753702403866636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 1153024869035114522) (lf 66528037642281) (lf 66528037642281)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 8043699245025388494892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 1022431475628900388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 7969840213335401267248) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 15436144742) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 9371864826031473524794) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967054547) (lf 1044959920871243838) (lf 14967054547) (lf 14967054547)) (node (lf 2089207) (lf 999920076306759742) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 1144027563506122759) (lf 12550627475) (lf 12550627475)) (node (lf 2072765) (lf 125352379449428) (lf 2072765) (lf 2072765)) (node (lf 193520355442768) (lf 7969849201842958352398) (lf 193520355442768) (lf 193520355442768)) (lf 3482023)) (node (node (lf 127005875298467) (lf 12482936890) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893181639) (lf 124809334865934) (lf 13893181639) (lf 13893181639)) (node (lf 893003) (lf 8191183119025716002848) (lf 893003) (lf 893003)) (lf 3473723))) (node (node (node (lf 1006739467) (lf 3506547) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 8412697176895033917484) (lf 7583703085) (lf 7583703085)) (node (lf 122609573945543) (lf 1044959919260631078) (lf 122609573945543) (lf 122609573945543)) (node (lf 9445818464107210014896) (lf 8191327243009885143088) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403094675) (lf 1035922481355735084) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1026922977675739194) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621060294) (lf 124809335406672) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007675) (lf 8560262142076933308496) (lf 1007675) (lf 1007675))) (node (node (lf 14832607387) (lf 119855828107354) (lf 14832607387) (lf 14832607387)) (node (lf 17047216314) (lf 9371981937213971415130) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076773038304280612) (lf 7969714097152671875092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162383)) (node (node (lf 7046897705) (lf 139651667968076) (lf 7046897705) (lf 7046897705)) (node (lf 7047159881) (lf 1022439171136667668) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 1153030366995988512) (lf 1859787) (lf 1859787)) (lf 3162439))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 131955220676686) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 1022413882503069718) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 1153035864554209312) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 8486529189186280128556) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 1022421580829409328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 8560289146082511536176) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 1144008872278605868) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8412643151291691417676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 999917871176597592) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2072701) (lf 8560289163674697580624) (lf 2072701) (lf 2072701))) (node (node (lf 14832377997) (lf 1080989263955099748) (lf 14832377997) (lf 14832377997)) (node (lf 4228325425) (lf 8855473108646722584676) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229092) (lf 1153024868632461332) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 139652607492186) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1022425977399590938) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 990896382632509476) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 1532083) (lf 918834385179476022) (lf 1532083) (lf 1532083)) (node (lf 132505178595533) (lf 124809335210040) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 140752253812792) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 1144014369970962486) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558541550665770) (lf 9371981929517390020684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350227) (lf 7010555458514021908492) (lf 122610379350227) (lf 122610379350227)) (lf 14093884496544902529118)) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 9372081028500401651824) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7674701301061115166742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293467))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 7527091331768779194412) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 1022431475360464928) (lf 114912724082885) (lf 114912724082885)) (node (lf 909391) (lf 1153035864956862502) (lf 909391) (lf 909391))) (node (node (lf 2214731791) (lf 13825064965) (lf 2214731791) (lf 2214731791)) (node (lf 16443187349) (lf 1026920778652483638) (lf 16443187349) (lf 16443187349)) (node (lf 1728707) (lf 999902478013808700) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 1153049060572987452) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 981896878013235276) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 9298239990318203011150) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604047) (lf 6936696425724523053070) (lf 8523604047) (lf 8523604047)) (lf 141304291885296)) (node (node (lf 15369314469) (lf 113261912113206) (lf 15369314469) (lf 15369314469)) (node (lf 8412634141899923931268) (lf 1022431474018287628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 1153011675298037792) (lf 132506789404873) (lf 132506789404873)) (lf 3457327))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 3288653839) (lf 9371864818334892130348) (lf 3288653839) (lf 3288653839)) (node (lf 44535523139599) (lf 140752723410980) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419363537) (lf 8191210149419573297200) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879587985) (lf 1106040) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407757334) (lf 9371873833230728282170) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967054487) (lf 1022435875822960708) (lf 14967054487) (lf 14967054487)) (node (lf 66528440295513) (lf 990906280384790596) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120409073868939) (lf 126452897726548) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341883) (lf 1135033558256894036) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 1153035863346249742) (lf 843875) (lf 843875)) (lf 3211529)) (node (node (lf 1035927981061849222) (lf 12483231802) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1022408384810631188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 7969840204539308245024) (lf 811083) (lf 811083)) (lf 3375425)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 14630469716) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022425977131155478) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 1153040262600785952) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833297) (lf 9298239971626505338924) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125265038) (lf 120958091026480) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974947) (lf 7969840217733447778360) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 918834384642424837) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1026932871938080844) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 124809469722718) (lf 5973385241) (lf 5973385241)) (node (lf 1711436586065690684) (lf 1044956074325377112) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14832607381) (lf 1144039658604183652) (lf 14832607381) (lf 14832607381)) (node (lf 4094107681) (lf 1080989262948466788) (lf 4094107681) (lf 4094107681)) (node (lf 1892455) (lf 1153043560330412052) (lf 1892455) (lf 1892455)) (lf 3293461))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 33538124898341) (lf 138553766936676) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 1022439171539320858) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 6789194543922755797030) (lf 16980484269) (lf 16980484269))) (node (node (lf 13758505101) (lf 1105925) (lf 13758505101) (lf 13758505101)) (node (lf 12282388643) (lf 918834387595395126) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 855787289937690684) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056403) (lf 1153029269363392572) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 1026922978548154426) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559979) (lf 9372081008709192351820) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029675210) (lf 1153024868095590412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457101795695841518534718)) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1022399588180606988) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 1153030366324899862) (lf 57731273498665) (lf 57731273498665)) (lf 3260709))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9371765739143089799212) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 1044959918857977888) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 990893084902883376) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 1106004) (lf 3288473613) (lf 3288473613)) (node (lf 1098981675520901284) (lf 9372026953419035902006) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 46734814781461) (lf 140750105632828) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 990906279982137406) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 1144026464598868044) (lf 14563942553) (lf 14563942553)) (node (lf 1548475) (lf 9372081009808703979598) (lf 1548475) (lf 1548475)) (node (lf 140202699612367) (lf 7010555459613533536270) (lf 140202699612367) (lf 140202699612367)) (lf 17249059056)) (node (node (lf 3691323431) (lf 126456051843126) (lf 3691323431) (lf 3691323431)) (node (lf 1630279) (lf 1044959917515800588) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 990888685782564896) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473719))) (node (node (node (lf 1384593) (lf 3457393) (lf 1384593) (lf 1384593)) (node (lf 4228177935) (lf 8855364991469339918380) (lf 4228177935) (lf 4228177935)) (node (lf 52232238784527) (lf 1022420480646676518) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419347153) (lf 1153030368069730352) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1135009369000935482) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005383) (lf 140752723673156) (lf 14967005383) (lf 14967005383)) (node (lf 13872496543863466033208) (lf 140752253911108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12684894363) (lf 138547525812308) (lf 12684894363) (lf 12684894363)) (node (lf 4228341815) (lf 1144046255204073556) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 1153043559927758862) (lf 1892579) (lf 1892579)) (lf 3326217)) (node (node (lf 3825541159) (lf 13690896460) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022420479438716948) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 990896382364074016) (lf 1958125) (lf 1958125)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 983124) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 1022405086678351898) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1153043561135718432) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275011216) (lf 7527109351664846848054) (lf 131953275011216) (lf 131953275011216)) (node (lf 62127843434573) (lf 140752723509296) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 7674701319752812838968) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 100064618512438) (lf 1220755) (lf 1220755)) (node (lf 8120639513) (lf 1144026463994544204) (lf 8120639513) (lf 8120639513)) (node (lf 14564262040) (lf 140752723886174) (lf 14564262040) (lf 14564262040)) (node (lf 141304224522429) (lf 140753059414120) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282853200012) (lf 1135033558995271782) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1441185969646010400) (lf 1144039658134372452) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 108203214782563297027211302) (lf 7674566193072293806102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227927))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 138553901154406) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1022408385615937568) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 1153018272770555942) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301739535) (lf 11543085063) (lf 5301739535) (lf 5301739535)) (node (lf 12416606373) (lf 1026920777310175286) (lf 12416606373) (lf 12416606373)) (node (lf 1080978823360086160) (lf 891816086956720188) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056518695862450) (lf 8191291220809935880252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 102263642062906) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 981897976518230094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 8560226075896518934540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304358756543)) (node (node (lf 10773096719422698307588) (lf 125355869110316) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 55531042054213) (lf 1022408384273760268) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 1153049058022850582) (lf 66528037642341) (lf 66528037642341)) (lf 3309863))) (node (node (node (lf 204817) (lf 3211625) (lf 204817) (lf 204817)) (node (lf 6936768500368374268044) (lf 9371783753541599313964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 846766896543399972) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 7010609521500759752752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 14630838362) (lf 5436219409) (lf 5436219409)) (node (lf 1098981675520786580) (lf 8043699252721969889338) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12544308436063486623764) (lf 1022431477373730878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800631) (lf 990910678028714046) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707979) (lf 1035941173053407310) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 1144034160575987796) (lf 16980091067) (lf 16980091067)) (node (lf 6376071201) (lf 7010609502809062080526) (lf 6376071201) (lf 6376071201)) (lf 3195139)) (node (node (lf 88859811120682653817520134) (lf 139650191573046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 846754801915494414) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992018976014504) (lf 7674674284960909033504) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359035))) (node (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 94566053740588) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 1022431475763118118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789224625) (lf 8560226095687728234544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422740499) (lf 927836090298646572) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 981886981401952314) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966907031) (lf 1044959921408114758) (lf 14966907031) (lf 14966907031)) (node (lf 1024123) (lf 999920076843630662) (lf 1024123) (lf 1024123))) (node (node (lf 14832328853) (lf 139647037456468) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866551) (lf 8486529214475047567450) (lf 140200551866551) (lf 140200551866551)) (node (lf 59930430971973) (lf 5903651739295679725588) (lf 59930430971973) (lf 59930430971973)) (lf 3260685)) (node (node (lf 7046766629) (lf 131955086458956) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 1022431474555158548) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 8560172043696106668064) (lf 1958115) (lf 1958115)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 126458467762266) (lf 3959775243) (lf 3959775243)) (node (lf 5302214667) (lf 846761398985261082) (lf 5302214667) (lf 5302214667)) (node (lf 16175177957) (lf 7969786163542802956324) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 8412553067204515938358) (lf 3959873587) (lf 3959873587)) (node (lf 5436448785) (lf 1022421581366280248) (lf 5436448785) (lf 5436448785)) (node (lf 2056437) (lf 7969930289725995352120) (lf 2056437) (lf 2056437))) (node (node (lf 1252013892092182534) (lf 1080963975187660854) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101717040758936) (lf 8855464088253328293964) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696389844703002698) (lf 6051198665889813790732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 9445872513900345000124)) (node (node (lf 270361) (lf 1144040758250029158) (lf 270361) (lf 270361)) (node (lf 4765294659) (lf 1135033558257041510) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1153012774138593302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 139654083887216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 1022420480244023328) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 1153024869840420902) (lf 7449927759) (lf 7449927759))) (node (node (lf 113259362508934) (lf 12214919222) (lf 113259362508934) (lf 113259362508934)) (node (lf 12685090981) (lf 8855419040162426601526) (lf 12685090981) (lf 12685090981)) (node (lf 5704933395) (lf 972880880249536572) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 1153040264479834172) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1144016568994218042) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 9371972923417646891086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944780) (lf 5903624714399380570126) (lf 138553297944780) (lf 138553297944780)) (lf 9445881521099734106302)) (node (node (lf 11342749859) (lf 138550008840236) (lf 11342749859) (lf 11342749859)) (node (lf 97926681115941660810297348) (lf 1022420478901846028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 7674701303260138422298) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522861))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 8412634126500250615852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1022435873675477028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488242360368) (lf 8191201142220318539824) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940559) (lf 16107217008) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 927843783457488954) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352199) (lf 140750239850558) (lf 14564352199) (lf 14564352199)) (node (lf 17114783927) (lf 140752253861950) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 1144027564110495822) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 1135032458745249876) (lf 16980091053) (lf 16980091053)) (node (lf 193520355442720) (lf 1153025967741452302) (lf 193520355442720) (lf 193520355442720)) (lf 3514795)) (node (node (lf 819747502366670982) (lf 119859250413626) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503794375) (lf 140752723230734) (lf 15503794375) (lf 15503794375)) (node (lf 892971) (lf 1153022670414479392) (lf 892971) (lf 892971)) (lf 3506491))) (node (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 401449) (lf 8486484153190006341676) (lf 401449) (lf 401449)) (node (lf 114912858267791) (lf 140752723427366) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 8560262124484747264048) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 1080958476085460999) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 9371972912422530613306) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878626533526) (lf 1022439175163199568) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2072827) (lf 1153040265822011472) (lf 2072827) (lf 2072827))) (node (node (lf 10805747853) (lf 1135026961925505114) (lf 10805747853) (lf 10805747853)) (node (lf 17047216310) (lf 9298239996915272777818) (lf 17047216310) (lf 17047216310)) (node (lf 107598678076771388835266596) (lf 8191075026037589147668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211535)) (node (node (lf 11342766245) (lf 13825114190) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1044959918052671508) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7969930276531855818784) (lf 1859755) (lf 1859755)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p31638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17482580a2a0bf019c0358290a0bb192c39f505b8c92168282ccf530fcd20b641688a3107615727cacf950881415e1a9825e909721c4425475580821d5282ac63d0b251da643f876900b940e681c805ca077017481d81b6a0a71b04309856505a60b440d983410afa1c2c828c849110e2262827c14300f11e4e4478792a08705348214877912e21dc34d504d89a21dae3b5805c8f1322443c4504b8ee61d9a824c0ef023d411e0a281268f9b221c3e64879910e21e434d477d911e1df23b9c8910ee541160a7904381ce01e2820c0e900f140fe0218795023d40f61d984d4a0771eac3b3476b8ed6044c433878ca0731da443f8816a06f0a3c03c5035841a0a423d6c87f0f5940ce4c7899100f140c6380870506f940be06f8078a05b054403c47099e4a1b0c2ee8708a05703a40d18075096d0cee1a9833aa0530ad41598fcc8fc31f843f78836a04f1c0436d864f0e7d1d8e37e83710ec53d3e7a7882ca04b0d2413d8e629f6b039c0d1485f8bda19647da885ea04717b442f88a310d23f12810c0eb00f1407e3f787e0a03b1f3c429c87110a5406e13d8274914322843eb87298df21ca43498326a03320f42af50179ea6224a7cfc6fd06c63e7a80ac0eb0972404e03b829aa023225c41e500f8daa18f4393500d8bfa1ac429a500b8b56196a804c4a70915401e1a4827b073140162058078a0071c1478e833d1e3e0acc15a8fd0a00318843a7479f911e1e7a7c4cf8900b93c763828605044e08a478e47d390721f4a7ffc59b0ba53ff6311867a9ff718dc393486590ca17b27fcc64b0e793fde36e873c9f9f1c1435a82b3056a3f3c29b475b8eb622527fac4970cb93ec637d84190c323ec27f9c631016209727f8c8a310591cb637c872c82cf1c14114816706793fbe321872c90871bdc30d834904f61c3c1cc882f912a225c3f447638dae1caa14bc6f7114222943b1875b112620bc14b475f8ebe210a14bc5230a421774345870885270a5c03782929fdb20b43b188690cb91416372830c89ff141435484fe9fd7191437c86d706ea1ca27f4c64d0c0d3f9e217842b00553f9637c87091fc73ea47f0c6f90daa18f439445978ace165a7efc56f0ca20f9437085a69f67108c7d94fdd840a07fc2c34fdb8ec6217c2f648618bda09cc43088970f853f662b7857303c120d63af88349faf152437c8fd50e12224c3b1882d11423caa7eac549083a190c37c86870d161c9c25a851e9fa7225c4174fd188663f3e218802a9f9b10a4212802a9f971c9c25ac4b5105d3f2635b8fc7812a0ebc085802a9f8b0a2432d4fc390a2229a7e0c5710ae600aa7a2c6f91e892036438880c9f7f124c2464fbd8cb63eee44a889710d51d563aa877d01713ee679188689f6f18447d2865b0f831f047dac8a310d13ece3188f769f6322943ad882f11421d8c44987090d16147a7d7c6f90e513eb6144865c9f5715b436386270b0d3ea67c688a08ebb1be43ae4fa78f8a214644388509f4b085413e82729e4f3c9c2f64fa381c60a623aec21506da1d723e3c5ed106621c4432475d8e5e22a43ae87c704f609ca7d0c0b104bd3e7e14f832684c7177c2f5865d04c611da7cec21b053e0cb27cdc60d1f331bdc3844f978812145a393c6f90e4d3e5641688a3100d3e4e24c865c9f23086c14182729f1f20b47c6c8a311253e2e43887c683bf01340ef4f8990ce1daa2ccc3a507cd0b5e026859903c10b3601a813709a20452080c2cd0d4a0b5a07fc10101fe1ada7c3c2a7066d3e1637281269f070a9418344e589ba139435b4f819f0238341fd8dfe9f030ff41fc8e049eff00e40a480788b3b15bc2ce86069efb06a40e54f7b8416174a6fdc04d044207826fbc20103fe09626f8cdf11bf60fac6fb4df187e20fdc6f84f7987fe100422c4f778e0a088c3034f7582a210447b940018016000426883ba9ee7013410180788a5b14b43034f71884e181a7b7c4f509de1ada7b6c67309713dae027840500f13da62b787010db61ada7b3c16b02de0b527b2c17f030a0b527b1c675063e01d42ea4f61881e19cc2ea47ab91221eaa7aec1ff1eb93d7e0a681a29ebb01340d481e28ffb223c3fe47118ec6224c3884f5b8446097c0bd833c9eb31bfc31386c70e393d5e20780788bb7176c38888930ec61f5c43a83270bd21a6a2edc5db0bbe1a6c1938f5590f2221c3ed4f5391461f5a7a8cf430ab93d3e451883a896b1d6c45244b1896201c425a4f1b9e3614da7a6c2a705a916162b685849e971e5c43f87809e931b9435b4f478df219147a2c36d0e593cae37c8643083a1c9c348851e8fdb1c0c79547618ec21fb27a1cf2310753d0638785df064d3cee38184c50a9610b42974f378e0613142a5842d0a6d1f6637c8f3b0ec6224c79b87d90eb62294395872d0d0e17643854f3786521a3479b4f3f914a3cf644b87d89e771be43eb88a106521a4c3954f39892a157279bc32b0bbe1c2a79ac40b0ba93cce37c882d105e1d8c3ad8893114a1c242ec87268677088c19d4f318b521bb2797c2ad06fd3ca637c872b114a1d6c41784190c3a3ca434a851e9e5b14343774f2b885a131429b4f298df2191410a87290bda2294793c89710c13c9637d84bd0a3d3c8e45188a09e43186c1a4870e9e3f14d435a833c9e3b14d478dc4cb099a00aa78cc6df0e85173e0368073053517362e680770b9d) (ReplayFast.packedGroup 6 0xf94243510da21a157a39ec6db0c9e1cf2887c6310162117a884c61b06921c2a799c6c321863ccc28f88a52211443641e883b0eb63c8c7cc85d90e4d442e791851f2213178c39350ff906a14827eec59f0b4a17bc7ee90ff03bd441e2d491058a121baa881c8390b7d44067d4870aa1ff06a42c350fd8c9e1b6c20184110b3d43ee32786db0b4e167c10285d69bfb381c6fe846b1a9143e610281dea1ef1b0c85850f5877643ce3f2805ca1e3189c363871aa1df224424550ed908a2202875c4111de943a618782ce8d3720d434d50bd8c4e42f2873c3b9219d439604680baa1c71d6c44150e182a2145a86fc2110ba1437635e85ad0dd9436e111833ca1b308442ea5019a186406286bc849106143561a7833ca1a71aec28690c311061bba868c5ad1f6f18547db50cfa1423c7a866c1c9059d432e7c7870aa193186c38550c783fa07bc43d4eef87723bba862c53908b1430e7e9875b0e1143063ab877ea17f04743c98758a17b1b1c2c250bb811a02f285ccf4f0abd42de2bd90b589aa42ce412884ca16318647cc50af9f1e1c32856c0df017d42ae3298ff6a15314342ae50a78832147a852c20f0ba1428e20e851ea143135484dc8211061421e0818126a0c31afc82ac50d0dd5414e20c8522a09318647f2504389fe13f426481269f6f0ee42bd4fa584360cb27d0c20f0ba93e76329873c9ec7037405f4f5b842a218a244c5f909113d0613588629e5716b43754f218ea61d6278fc4191e493c6e017906091471bdc82942638c8e098a450c7051eb5176e37b85da912f1bdc7a048918092426a384c6f70e11223e13e8fb6910f1c0c78d475d8c8a1d72442c20d1ec521fe3828f1e90fb1524795487b8ace421a43ac701114121c6021904890df159c82a4867841a410a432c6f71e41216631d8fa4909f18c47d0436f86de3e72000c3f500010cae37e832a8af715942bd4111806204422c9c5670b2506e601981b8837700cc0dd41b7806606da1dec03507790eee01a83ba877f00d41df409f805e027a050c02f0141026e017809a813b00bc04e40a3805e028a08fc043023d04860218120823b010c08e40b9808202e20ebc04503ad04560188114878300d41e041138062044a1eac04707a90f5e02383d687a7011c1e943db808e0f6a1ecc04707b11cae37c872a8b2b159c2ca4809912e202240fc897103d211e44b88468edb228c3b648459146213a3e4c8a30f91004643380108fef219c3fb47af90ce1eba3bbc8670eed206643388588f07219c3c1480190ce20623fac86710011fbe43f87f48f2f21fc3cb478b90fe1e2a3dfc7ef0f7d20964228824901f2114407486390e2219242ec87110dd212644388849043221c41047fb910e21223f2c7e50ff5216e3f2885c90571f94415481b8fca206a402c7e5100920e641c885a8fc720e43f147b790721eda3d8c8390f611d5e44887568fe722443f947a191221e823a9c88f0ea51ece44787b28d3721f434d476f90f61a6a3b6c8750d3517b643185ec80bb1dbc02e47678eda01723b2c76700b91d663b2805c80231d6400847578eae004284fc3b90c2a1b14222809904be06cc2bf4fef8df23fba193c6fd064d0cb637e832c86531bf4194470f8dee1c3a397c6f90e5d148e37d85228a3f1bec28f45218df61482292c6fb0a4915f62b2857c8aff15942bf50478096411a82ec70120b9416e2b7905aa103129c840507d8c4641f219dc70506753fe63808ff89fef1c047fb4f8580963e1216bc20105ad42760ff81de9fbb15b47ee4599809e16627c3c7051f0d3df60ff8f7c9ec308447b041e1809a07820f1c04d03c5079e02681e687cf013c1f347418e021d0239fc7010e7d1cf6380873c8e871c043a14f198e023c620f2c04d03c9072e01d81ca8a671c0c29945318e0614c219fc705067d14de38185368a5f1c0c29745358e0614d238fc6ff0e3d06c62b981b0876315c41d840c1809203022d3c56f0b4d02fe02480be8177012405d40bd809202f2059c0370165049e02581268b0f15b42c3458b8ada162a2d2c56f0b49168e2b785a28b4315bc2d0459f8ade167a1e3c03d078d0f1601e83c4879700f41e543c9807a0f221e6c03d07990cde382833686731c1419c433d8e0a0cf22c4c56d0b1116362b6858c8e471bfc39147218dfe1c8238ec6ff0e391c6e37f871aa01b1c0c8064fd9809a3f62692c237046634923a9c7530021426e05d808f0122181a84cc05d02221e243b34a8f850609ec547509785062e9284ac6b7021a025a849c5ff0452089c35b9091898e1324015508f9bda3ae42ad8ebe812f17fc2fe80971f8142366f68e930726398a845c027003e10d2844c19b032a021c05950878c7a1652842c5451449420e02784fe88ef105c24a84769abf357c1338e42a1031934211848ca0ff012c026830ca0fb193425386808e231bdc388507b8ace190436c907ca023086c1b9907a912b404444a507d83aa165283dc64510231bdc40850798d82184c385c6f70e151ef643887bca0ef10747925075861e0402839c79f02b141c610d8f9e8e1b1bdc3864f8d839a09dc13948a186ee4172408c70b1f1a22823ebc87110211c4638887d6a0df227c3b08394a0db137c35b506b807200ec153834f05a941a610b83431f3d419e2fd8680a0cb3e2c3ee4f559eaa1a6a831c1eb18f9412e825805ca0c3)) (q (ReplayFast.packedGroup 6 0x211c4415239829e48de07481a2a46b0aac08b82d0a467098412e81c1044a00aa918c85d0cb548be7918726a45b3d0c3934fb99f721c9a78bc5911e2d48ae2629122a2b718ac8ad51718e0a45c2914c6c31f31489e25884b901be1242912c107020a1ada911c3d30f0b20143c2446389a2485222dc4630be6116a910c2b3044e0cf290fc3eb073e044c0e783baa43b1e4c08e515f8a2e01cc8af85d4a43700bc06887588003000404e4663881e12e433686630c0d481620885d30b1a17548fac61f0ba5466e365858ca25b20143ce448f89a20e7c1dd44898912123a815c64f0e853ef61b6836506d22a92789c55b1e2538661dd87e50ef5372603b91ba9b8f03ac25c4dc588a612e26c1c073233534f607582989613073c08944a383e23c6a250c5392259073e3f2879082430a0c855873d0caa1284258921b086e3a248158e81081a12dc03780c301d2037c0728dd51aa234ac0cf807d013a1dd43b887970efa02e42398e6f07ce13ac0148da103c2073c09044a1a1561cf432a8d3d1f7a128406184a305322c2470344a1a1561cf469e8fbd1b8a1954250849d1b051d5604087549b8b195424c8d839b06381a250c6551f7a1cf48558d3d1fee17ec2f784a11c2a360e0738299161301cc0d144a18caa0a4c25080e70312061c14c820704bd128632a8293045a381c2508dc5053207a4106820f040e08046ef8e191b8e37240d38045161204d46c1818f1a43063412f4b09806608b43b28f1b0f5634840dc80b10b562c226e2c0e301ba34846e28d489f7b1cf48558d3d1fee17ec36e87411d1239e46ea84a3093a15547408e85030e34ac7428189030605c46c28fbd025604d46d08e5505e20de4823810506793ef6742818302e236146dd80f100fe47d40884ea98c1a3ef269ecd3d1b173a242ac8e789a7b06840cf8655052608b4902829900ee07a4106820f040e080469e85591d463c2c7158e47071e00cc0228eb9049e362c69c80bd004601ec1f3809b1de61dd4725c3f10ed134f611681a1033e3c247548e4b093a12841c780451e363b141278d3ca40b038c06e8d8b1e1234f46b78499093a371603e92050171362e2ac85571a72359c7828eff00fa026c3ba87710f2e1df405c854308e63bcc2758db110e247c46c581771b89073e1418655096210dc90d8e37008a073c8158e81081a12dc03780c301d2037c0728dd51aa234ac0cf807d005e02747428775089a1da473583f70baa3a2a815c5572056375290dc0eb096e486603b829888ab18bc225c6c90e450c2e22584550c0d0c0e18586ab0605485e077811ca3b303648ec410982121ada90ac0ef0225484e08880090135484617b82ed0d6d483e17d86b6a41b1ec43bc520b8b020f22904c44d0789481e0788112a40b47dc04f52038f2a48063c48112a3ff03bc08987870f2621c28fec1bb03ae1ecc3d451fb8f621e3a8fcc2df034e075a8f7c07d23dd47de3b9877ea3eb467404e51f380da12ca8d4c1112352047a8f7c0b923de1dfa8f8c0f502b6047c3cb87a2a3df1dcc04e51ed810a036405e47299e463d4c39451eb8d661a9c18451e99f5e479e79f83269f7b3ef47cc51e585a2478e16a91e18412072a8efc0e71ebd477609691cd01ea1e043cb811ea00b00f480251db8b020f328ecc0850165475e26a881f11053af642486ec9bcf3af475985591bcd47562ec8faea3a741442bd51d18d260c9a8e7c0f50239473604080b8a3970fe468051c982920b528e3c7671072170a8e2c2f102860c7a8e1c8530b2719042c951c1a12214028dfc6d51fc23f0c43751bd843609d28ddc075063d46e642488a6a36f069c0db51b58496072a8d9c3c908b146c606e8290a35f0bbc0f251ad8e0a0ab47a451ab8ca207742d351a98f121e528d3c1f71f11469635d870ca3471b0c86451a1855a0ddc19c519f8c2a45ea8cec7770f19466e0368298888b106422248299f1220a28ccc6cf0e5520a64148514a32f186438751958d22178c28f519384460d4c19b519191562274396872b0bb21a1c7cc518f8dbe0ddc39f518d8c5e1c728c5c2ad0d6d45a63679168a3131b247a651878ca21b841f2859ea30b191439651838d861c328c0c6c90e3945fe3688878a2fb1b2c35b4521897a14828bdc3b90afd45e60e482d4a2ef0dfc8b95175869e3e1a8b9c34f22a145c6153916fa1263e1a8b6c3130ddd45ae7f38606a19b1b2c86651699f323ea43955167a1260cf2888c651222145963658584a2c7179c28f5161810a00aa8afc6e10b4d457609f8126a2b707242c3515983aa09ca8abcfc320f545560ea907b203b4074171515382ee0cf28a8c2a706713d6e3238f5aa29f1aec3618b6aa29b1da43c0514b80ee01cc28b51498d7642c27e4c60504b90ca614f832883cb080c0f247338e6a1ccc7e48f76a28f053c28b914580e2068a8a1c27b072945067c78522a27f053418f513d869a097289dc06d097144e615382d0a1b70d4c86d51378282049a89ac1c90c561632899c06d0a2d44c636190b11f1e3c7a897c5dd1f31400e0b29002a25b109c887512b82ca448a894c62f06be1c8a893c343042e0caa892c8490fb5448e21385390a69448615386b6a23f18c40588462a0730fec0fe903909494476452875b1f31446e30986c11f31446629e8722a22f023c060511584463e1a889c1c104b13cce25e8f32a223) (ReplayFast.packedGroup 6 0x33b45ff8d01019a10ec09980a3176f1dd43c5811101de0e1460991c519b92c9696d92e101aa16bc5928c7325c62fca592c0d50b5e10ec59245af975a2edc09985ae964b03545928bad17ce01140f8819f1e352c962b78133001e2edc2d7c04503e23e243c68111070a03bc5e091c5175d003e05187750f161fbc0888005001e3c6c1de85bb0b5e2c92251c56f0ada2f542b883cb0ae608b46668bef196a2efc1fb8133019a4b3433c8cbd03c210ec2518c6ea59b15b42b883cb196a09dc2b78b29087e4b3458e8b590876143465e8cc1081a371a966c56d0ae20f2c65a8b290b622c7c5ad850d0876330465e8b8f82a2133e2068516887f2ca42b6856f259a2e245bd8b21171e133c31a84190a4a10ec21f8feca09b21744194b298ade413496683b91652418e2d58b24a09b16dc2d68b2307722d8a629c62f0d420d7c5a087230d66063412582d498174b9467683f31a01300e629906318c92f5633a85cc968315b431786a106be1c8c29e8571079617fc978856f04ba09640bd80ad014e063497d8b410416174c03283e908223f0407680bb17aa301c6018c8517de31bc06981ed25ad301e09d813317f1300e601904c96834bdc6058c691682301c6558bff0412300a5a0c5f7025204ec096813317f22f8c28b84eb081a139c33f8b40980f301c826c39117d1301e96d8c0300ee018c03982091f82145c6408ca118d603b48268ca498071ac435986a105a24bf40868fc100c2301c07880ef1805301e08887870f260e4418f8c0705b2047297ec391070a471464352fb8bfe4bc435886b30ade15cc350804d1bee078c7e082d105ea0432605d2db0ade15cc6668c85193a30845f78cb503f6034c104813301e20fdc088878d1f1201140218c6f18164be617a81e2a5ef1acc350830f05a1413606983f7008a413297ac0d925e7021405d52f1807600dc12f52ef819a4bb603f809aa5d7052c28b4f8181ae03245ed47d18cea0a3433c85730ade07842fe856d187631246218c4f188e3e0461b813d006a07f4374804525d246d45d9845d01a210ec7c48b250fa2075418c52e98d661a8416752e7997a156c66051c9a3920c7a629c1f703e2314a972c3fb07ee339281dc1a720754b7e96f87648947011425152e1a5b62fdc6728bc718ee04cc1fb80cd25c14b8e09992e1808a07c43b487650eea484e3c49212a5bf1e2408a52dd88ae0f2a96dc031006a2fca96cc0dd05312d062fb85fd090e2d045fe52d78062426267fcd010ab6342a5eac04500822f52634cc69192607b463e4c6983f607c46344c4d99fe31246268555188d33fe96b8cfb0aae33fa96bc55b0ab2342296acbf90ab62fda969c1510806145a968c799023d2d062b78bff17ee2fa45f3865717ea11a42c88b40a59f012c0818fc0a59b15b42b78b6b25972d742d58b64a5932c4c58885ad161d4b1e2bc8c42a58b04b408f4c0f808e010c60752c382864b0635386b10ade15c4281850108fa0f9a95fcd0d0dd232b295ec7370e9d4aee62592b999fa156c68250b78c2a0ee485b52b799de134468652b59886134462452b3890247b2958c56d0ae20f22957c30f07294ab66868d030ab63142955c44d080e0f1a6b7c0391add4aa620380e508a212e2953cc4b194e0e4c6484dc581ca3712952c0e50965456e6288cad0726325a7ffc20103c135be07e80871f812f863a28ff897bf103c33b80eb096d262e363872282bf058c0af802a8fdb18dc3678fae85971b2c8ad40538086350c5ef80471ac62f840298d610d964a7a029c2cb1a822f840238d6309d635a427b8bdf09a235bc003800500a2014c36481130f1a1fdc1dd84370aae15546b68d491ace14fc07484b302e21fb2165cbe1008e358c2758d6917be01146a682cb058e1b2c6a58d55253e35844c58d71040a3ffa4c5c6e90af2262a94fc3a507912f860238d6309d635a427b8d6f080215546b34bdf808e358c275929f1a924a940238d6317c22f7c89b810509f54a960228d4d008e358c5f08bdf05f613ea951c64d05314a7e94f8d6889f713cc27d86b6a543080c0f1529f808e358c2ab84f71add483e7c2920f024d0ace1598227066d43e62d390f90b3d4a762c6820b0b090f0e31483c30b1948f635e923ca537038c075845ca45b1434367922d0abd19c6338866b0c0d3f3e35a8fcea53318141138229110d4a5e1bb8f18a52b1b5c7d752938846129c888522fa45e2202948c4270a5d4a3e2869018a51b1884945c35123014a2644086eea50f0e3c3774685a2021c9a341c6850bde1a0a942cf8f0a494a0e7cc8f8f21454a0641690a2a4ff3d3c854527da2123eec7e2527b9f3249e687186eaa4ef0f948c3926f0a0e169c8238205004a077a93ac54d0e8549ce92f8658a4e321144494fcf8a6e10cc7e7526f87ca1b8427e526d8b6e1baa8c5c705231549ae3a2871ca4d348ec2be5267840e0a42932c2a50dca0c1a931c2ab01fe0b52930c6ed24bf2124436525d851208ea92dc2ad066d3f163088fc4a4b316dc32d52578b8a192433d52558c963fda929d1b91f5d49464258832a49f0ecc220524da14620d444e870ea4970c4c1b1906920b341641ca52498e021b7c923c2a50d6d491631b860f093a1962921c1a903bd43a60d990e8a4831aac1675231a46222a2423c84710d53af675e88a6a47f16dc2be923b0dd948f62db857aa477))) (q (q (ReplayFast.packedGroup 6 0x226c425857ea67713142a6852ea6731aec34253378c92167a99ac15b0f3e1e1a901c0ef240548560959214a667050c1788126a6631dcc982532f88a202ca085c07300de068a084c10b02114cb603e80c501394cae03b8516a6530914303532788d24c02992c03507e63e228eec081018e04b48ee854323e14c8e2068078a643100c03c52cf81024b3a989c02f01aa04b402193130eb14c7e402805ca63b101c22883c4a63710dc04e5319886e0f1290ec111243a1e1a336c66d0bad09860a7851684af095c2fa8260a62f397498ac4110a2d4c4e3c9811ea62344b41eb52018dc6174a7a5cf4b0239209e28a9201104d4c3e2c085d2a61b102c1e4517d854a45f2985c3a507fe0f12984c45109654c1e068843b01394c1603f809ca6071b742a8920ca6030fb41e952ff842201e290bc14f01b6068a901c12b2406485a7b5c07d018a02e217fc151063d0be617c82ff0d6d0bce1cf83d285d70bcc17586b69c97082c7b548f191e623c403c4019808e392a00ac015003201e297ec013002e01e2162c2c5056e1ada909c77324254bee03692f780e2145a972c40d01d212ca971c3a7078d4b86023839f21e93db62078f6ca5b708442e942b985720b1c35b51db88a2476a96cc133240d0226044808b0c0d4b5e23780b8a417102c90552cf88d602e2966c0310ed54a0620684b8a41b194c3a152098d761c2a855c551215511561ad8454a3ff0ea41e540a1814248348db51af81e2044204fc235013d3d5e019813100860ff48d34df78206411a69ec021017533660f581a70375335e10882090b0d327e24290ba8d3704ac8ff40f781ea03dc34d852498df03ac7ab4c53806a0fd47c44c21880e48225fccb87071232c25f8c38b070a32125f3cdf703c12ede5db8c85072632725f1cbc70ab62f225dbc38f072232025c3c38f070a327a5a0ccd90ab6335a592c08d1f81259606391dc8fc730ac2ad8c288fa3012c02691ea8b5f12f4940443f8ab63292166c657188d003e5f281371891001631786a106be1c7439186a70d6217fc2b68571045a14f41e58005001e16bc62182cd02ee063460b825d176601fc1a5809b188e031433c8dc709622f4c2068401090213f2166c00506be16bc007862f0d421c8c29d853d0e3a2f94166856d0ae20f2c62185ff0ade08b40a9817b04ba2ecc13b8bd5189e0d2c62386791b8e2ca421f840d256a2d6c3c7c5b116b10d2e21d80d101450b3600285af17ca15b431786a106be1c8c29e85710796310c38e85ff0ade305c0c980f1014e0b3462785cd0ce62f54623825918720fcc97d820b01ae30dc2e9804503da1044624813725ad0b362d7835f0326029c002856d0c5e1a84391853d0ae20f2c2ff92f10e0e1ac435982cd069604347e0877980ca018428b434b8d661a8402581451f82145c0928077063e0b42166cc1717ca310c61f86b10d661a841168c49256a0b343c787e306960c8c62087791f82043416a824b18720e3461d820923891de62b6856f12d625942d689668b5f18bc350835f0e4617fc3598187030609740738f5f05a1003e002862f0d420d7c391853d0bfe4bc438e856d0ade08b438387750ef21e2c3f187d1164a097c12e820717aa003c0b885ae801f2c942b6857107961acc2b786a1187e310c5d98c17189e0d2c0bb83f717ca0b445a0808d17a603145c38115001e4ad421d81510a2e10346234b87825630148e2836518812d065a0811102564b3c6024b4181da03bc7e0804b18092c960bd8187182d1f463ba878b000a18bc350835f0e461c1c3e88187031a2f940788b25187604d40884b2597ca03c461f87790fc61dd43c586b30d4208b416a81c506960444191812b1882471460247d18fa2054c002862f06be17fc12e8bb30b5f477c2d747d182a618bc1af85ff0132097c12e85af0586477c0c945bd8256485a2d7c62f0bfe0d7c12e825f0ada1a8438e82070d66436c00287230a7a15c41e592f105a248d40c18119187630fc1c08c410b5e025c06e82990b6b1d141be45af8bfe097412f820700ca017c28b87d1053100162b6862f0d420d7c391853d0ae20f2c29d85ff0e3a15bc2b9822d16822f54629825f040e00140bb82c30b5e33346108cb5177e327401a83f7019a4bbc09c81fd0eea1da402281e118dd16be317835f0bfe314c12f8b410d421c74391853d0a76081c00282c30ada15c41e585af071e32822d7c22d06be2d042b7856d0c5e1a8438e8bd50bfe314c12f82070e4614f429d800502ee0b0c2d785b48947128c3ba45b5871e32aa2d7c0350ade15cc1fb838f17763074066807f03c2026c6358775008a07c4251c19f0ed100162b7856d17aa06742b883cb0d661a84116819325b60b440a984a3164a2edc0028bc307ee0e145e091af0b5e030c14c40058ada15c41e592db000a2fcc2da838517e116d61fb80cd0e9e15bc8e291af0e6e2f8c5f38bfd008604b40f88f1b08762fdc2ab8dc7081a2fe2002c0cd02a609dc2b68571079615bc09985bd0eea1dcc3c58111000a03bc1c28b8716520fdc21f85b50ec92e1e66a91c5181916f609980cd02a609dc2b685710796026c001800900fa04443c685bd25b22f622dec56d0ade2ca41fb843f1f1216d62da85bd170d2ede5e78ced17fe03345db80a3087634f46804bb782662eda592c56f0ada2f542b9822d0cf2302c0f08b25179e) (ReplayFast.packedGroup 6 0x513e1ac86cb226a0b2c0e49179219a335c2058257015a3dfaa26c2b10055125e31c8496a47b0ee491e544b8c5a4d6269dcefb087634eaa24c3b3021e1362a23c81f09a9511603985d6a8871ef411e54418d7e0ee491e90b309b1125e24b8658908f18e42db860b0772125c91e88470cb13cd615291350596509c8668cd70dc63cd2a1fc5a90de950f62e793faa86f50dca0053d38b424f4c2d34fa78c6a16c49ed459584e63e9c2ca505984360a0c82c8326a87716a416553c185524f02a1cc64f0db61682a1bc6fd106220dc43c901f286b17a419654338786509a9e0c221278150c62f9860504bd50be1d49424a85b0a2492553498d7e0ee49a4923b247902be05780a9017550ae0e685a0a853123420a8862a847466ca118586a84f44d4165917d0752508aa12d1350596508e20583c4a843108c22f52598c164962a0fc63b0b6e3f12a0ec36513d1506e0138168a83304240b451798d9645e29ffc3b927fd3dc63118f708b134c2c2c454178dc2416aa0ac07300da0a42a09c0e3016550460b9825ea81f1874431540d8382097aa05c10326650e9e1d38434a8130a0c51e5115869a44527fac6391fe9501e037806d063d3f3e94c8fcf06792e6e14489be97232e945c885ad173550162db8b9ea807217432e5401897a500291fc60b247d500620c8524a7ff182c2db923d108e196a9fec3a707954fee106831ea7f31b1430585b7097a0ee420c857b24a2149299fd33f06794fde31d865aa7eb070c015524fa49e16129f9c3a707894fc61bf8338a7df161c2c583ff074a18a41e253ed84f60a0c54853eb809e0f8c01553e9840607829f3c5ab174521164228868a1df17ec2ff860521dd4f96107829a9c9b39341c383891b994f8e2d88b8c9c9b39341c58dd8a7c312f4292525ba6161614202925aa7bf0da44eb525ba53a17542c24f19a4b617ec78c53dd8c2208f29edcfc524be4e5a9ecc6fb097a21da9ebc5871e6a163219fd2991f9e0cfa94ac36b25294f567ed8868a7a710142eb4f8d8c9219fc7c6905aa4831a7492051138442444a9e8c5a90cb548c61419230a79f1b049e6925f26914f362db84cca7971b5c7918f531f5e17947cf53c98c261b042be53498b6e4e5a7e8c6b505563f4429b45318d9e1aec3f487e70eb63c8c8ea870a899b18ec9a444cb8862057c2988533099a10cc0154431899610c429753978da64e5a034c03b00d600e4034831f0201450620c914122354f1e8e482cea78b00ac027939ea78700a41d6939ea78307040d853bf854e436a9ded3bd0d6a14ba9dec5330a5e1a8c26582cf0382057a9dcd2310d9e0e349dc53bb8c4a088c12c53b98b6e3af675e87eca76f1af43608b70a76b488486d81caa76708442eb52318c6e182c3f685b724614ec68c785fb27314ebe1a2821b20f2405c7cf501d83aa40749d6c5ad20f54eae1a2870b11263d4c1b386d71f3e17948805393912617949c953a98446496a805c28320154986930865a8f7f1efc44f5101a2023eba9cdc5ab20f51e3e2db878ea7030ab49c040f7898603da8afc41122bd459e3829166a2df1c148b746018c024e6a88ec60d2239476e20691da904f04dc41352e187d64b82050c1eb014149362a1924ca1271c1484943c386b20f0a9bbc3fd26ed4d263069348a6731b3c99c531381ea4c4a902c2112409433e25e90cea1cf1b14873488f8c76223a9cfc64f273d4a5631b9294a6df101c9b75041809641029d3c135235d4b3e06592ce813f033c04f52d781964b5a8bec56d22f94e96098811e97f30c3c5fc41138266044a8f7c0c523dd123e1f7848e88c704c423153a383ea06da86ec6d121b94e260719388a61f082c987537b880a4dea9b5c40f26d54d661ae9358a6830d449a051b783d646da91ec60b2479495e30f9256a3571b8c8d551b5840e46d2863c6d5218d21ee36a887a90e304ac438486f8daa21ba1b7c6fd06dd21d636f887480a70104029529f87fe4a7a9d0c409256140ae36d902aa26b1b2c89a509d835242722ccc3ff0b313df601d8f7ca73f1b6c87c539d8b8a1d3a9cdc109012a05a29ccc37724b5447688e9294a6cf0aac9b350299f9a40a40ae833ca72f0c4c376539586be1c829c9cf53064d0f0e36581c9109e0f0c112822100560aac08b82d486b70d6c8c05391a616167a397c523096a1cba9c7c5d90bbe47a29c6c6e30b4d40b6106902ca7170f1c01180b2a713081c125829aa70f083c2eb538590ee1f2c171538387f2035c3ac5381a1b60a42987c40b261d4dfe03b8071049646d401080b28b4b1b842d2537d808604c43b45165a2ca072a0dcc1a703714dee2cd83e6a6f308346c1831ea6ef07f409e8768a6eb189433f5373806a1fbc3b4800707754dc62f785fb04b14dbe01e80e508a201e400e83c6a65f0394997536d8eaa1e1a637c20f18dd024e04a80930c0d4dae33b8fa0a6d311449855367855200aa14ac0eb05294d9601481caa6c70e94610536181be12ca9afc64d0846188c303535d8c3210642205041828241029adc6dd20b944863829120a4970d0c92553598a7a112a9abd0db1eee4d560b0815d1f814d4e311908126a30374448534f882e11029a6c50d0dde1a4426a534b9f7619729a4c2830cb54d1e20083e69e97473407a8f4aa68b18ec13a53438ace18d47ed498b8c4e262a9a0cf870d924cfe2fa8722a67b)) (q (ReplayFast.packedGroup 6 0x86c141863b0cba21ac4398f3d1e4e1d7c3479487250e158a647c4bd286d20963c38110901720944058c8f13b13c6631d8fc4991f20944058c8f13c920b624a85431059323e412880b13be1434412880b0ea21afc37d84bd08320a4c24e860f135a3fb414482150c76054c32e886d10d621cc41088091e4e1d7c26b8443191e158c08780990e2e3d3a416c82d1e3d2afe1c7856290171d441ab880b0dbe4e648d083770bea054c78c8541157e40f485989f6a07b0ab483f8357207942ce4f88521106621744f9941f135d2afe156907f02a60d5c55f903d8d8e2a848b74abf8a1a150455f8a211d67439c5154abf8a1a183c24e855d108220f4425885d1fa648f4a008a7d04f64fe2550c03d00761632405c75110162afc4fb89f106ae189c36389c5097a143435f86d306261bbc81e88831062207c26a83b30b0a16a455081530a4a26bc2f193da957f27dc35f8abf14ba2aa458c85b70c764f6a55fc50d06ae1afc25e8abf061e0c4c5238aab0d920a9c89c86110b6e0b3c746c10f0366135c859857c957f12f428683570d7e2afc5238aab0c2216dc37a88891106212c40f857d2312135a55fc4bd0a1a0d5c35f86d30dde220c40f84d7021e1b247a681b3247e27ca54ec56d1d65292e9fa942290171d441ab8a4b0d8e189c4c5880b14421d441ab8a4b0d8e189c4c5880b153a0c4c4e54a9d893a1d4431386c70a1a40f4a568e8d280e335c18f807502a22a72405c50d1016511c25e903d288220c44419401103e054c550480b8a1a106435f860f093a4a74405830f0626183c25e82a722720b3c08781770366135ca4288231042084c3de94ad24ba26aa405c6bf207a1bd4405924e949714341ab86bf27ba292c55f8a8116f21b4c189861d07721bbc44488831096207c8bd84db231306cc08791889497127452583132691292e3078a4b157a0a2491e85b70ff621b43305349893a183c28686bf0da64d243778a7d11120a24a0153f98c7619729eec50d0d7e4f749fc88832882511e18989d0a8831afc37786d313a14fe625e881f09aa0ee451553dd8a1a12f435f8a97253a4f7418989cca7bb1afc37786d313994a7624e860f083212f44448883111620347e9881f0ebe110ca0084d70ac602640a9810f1e9f06740c94eb3a2420a9c2639167284605840e1909095af1b7427e4aa1854e0cf411486bf09ae135408783b322724a74a03913f0166064a54bc6bf15412096a5089d9104a1b7c3809427104a1d44a50835f000a279454b830f15ae2bcc36482a524920b4425d810f28812b5e25e86c9054a0b44087944113c12a5e41287512942143400286bf0d92492425d8a9715e62a861dc90b524792a7625c8eb2952f0d7c9fc849d0c1e143435f94af13c2158c2db819d1e9e1bd2412c751294214341af86bf104a2b6c56b8a97097a1b4c18986ef1106207c26b8a9d1f422b6254ec10f0d7e159491f93d903660a74a5548258ea252841af8fa10a1a1afca518153288e0c4c5508a9d27ba2a7c25e884d0772209426a54478a1a1afca23860f093a52940ce945f11123d3ca33545f8dea1bbc2db86d3153d3d3e20c84bd1112220c406881f0886517c26b4e8f9e9e3c7a746ce8f1d1a44ce940840d226552ce2a19076a96316a48c35075904221242be84d70dea06cc0879074a95f2104425923d13c152b624e860f101620fc43685630722197433085e3249f16a492754ab8d920b52a23c6bf15f62a841dc86d30dde2bd444184bd288d500e31d9402a07b1afc41088490dea1bbc2d48691207a16127d0c35f08aa44d416581c9284a4c2c2058029273e3e8486c94a984ae529e0c68100a94b143435f849d0ac6210441f884b10924f748b6c6d322d9439e25e90e6a947528c54f94a515413fb64f289d91fda277a9fcc6df02a61c04a1389e513b2277c9fc89e0a94b4fe454e54a386261b4ca5184bd15ea4d2457954a38d7e143437788831fa6207ca0084d507722bca7f6c60f28021274141863b1fd952869df875106be088c31794a102f6097c12e820702ee1c4c9cc8d83063e44e2a50c4550ea1527e02f802aa19b0a94866549d8be614daa4dc82109a9510e30d910904f60854a21889a8c7f159c31f841d10c5526609284c90219525e0e6905aa2ff159c8bf5495a8fe1352a49c5ad164d51260e4919b289245e2373c8210d861bdc2b28fb7077221e437384d4a2870da48a154918dca424aa47c04f212213ec086481782221e2c40b548d859619d4a27548ba61616127e8cfd1291317f435b4fd185523f42866c3592199521e2f48697064d393ea2d8e4e95870da45615485854e4352a41c3fb0ed152062d48fb6a8ff16a41d985848eab1d54409547d826a135aa3dc37f222951e680b9108a8ef105c43154758c8e218a8a6d1cd02724532a39c04d009e169aa38c27b137551be13d8a80a8db1064221545ba8b6399242cc1d510b151ae0a993bea8d306a40f0546795e6212c91e546586ee4452a31c387072637baa30c031006a13629eeca97247a2a7a8a6c3fb2299223e0e6888e8fcf18ec1b282170c221f747a987bd1f1621743f3823b27ba46f432e865b072a0e640fa80c5265a0fec09c904aa85750ac139545f821e02640c9545d821e135aa2dc3891b9d51661b2821b0655515e3718f8c86530d8c194545580221e62a29c5670c7e218aa28c4c50d6d) (q (ReplayFast.packedGroup 6 0x162482d548b8c3e1714a454589a13a1622a5cc5170a05525e2d486e1292d52de1ba91dca96b07543ed87cd05c5522ea4585a2a95f051498a54ad898a152ca4d8f36a957153481554498c3e512288ec6372239529610d94468ec71d8c8b188a70bc221e28d1c217068e468c80b8326a9470d447c385f52515528637e8217281f105ca0750d18d7e4342a4dc6e107ca49bc6fb8506a9031b241a89170a2c71bec39388a722c62292a3fc56f0b9a3462a3ac84910421afc26d947f0dd547a61b98645043647a2a33c4c52359112e1ae844aa8bf21e4418851ea137135c84d851ea8ab1b241ae871ca67749d42fc933aa89b4d4424554498b8a19f2a23c647082e3f6aa20c41d28e950de2fd825ca86714e494845858c3e16128eac8991042135a219d1d51f31058e0b184330a6d441e8c3910724dd508e312825ca25f3f4c3ad912f27c1468e1a391a2817b036c05e542182ca436aa0fc2af28991f661b387d8a8073afc76386e91d2545ee30a917aa7ff14ec22a53f98bf24fd29fbc6dd0d6d43a61bc90e894972a8452553498a5e05f429b47418e824d243a15159842a09ec8ac53f5898a153429b53dd82ca0a9c9f845358c0a14d29edc6cf250d4ec60b28f36a75700ec01c82d4a75314ec79d539f8e4617cc99d4fa18d9214ec800482f905e3e82925c27b24954e462a7920ca4eb1b7493a53498c961d428bdc30f07721afc3fd882122f63edc0d986e90202043c26d53178236140294ec3e50dc2194487c529387ca43e2943c36d23b9493e324924ea4ff1b848b348618ace19040ea8860a0031c7c80087229f973f2c78f525d8c56512292dc5c5230d493e2e293910b0948fe41a8f1e8b2f07542cb516390f23f4c8b1521d8c9a129c33f5219a71e4eaa7d6c6111f5947763228faea3af1b8c82d518983fe07828becebf1d5e13446c3516f8c360d24880515f88164ac28a1c50109fe131c1f34be784be06a45f3512584020a4287ec16522e543a636e854d0e8142e603892188e4318b439050b3869e4ec2390c53d06ae1c8278ec1651e3941d62a68ff6a07f1544949502982ca0ddc8b950238c46129ca104fa18692450a79ac6bf23ae45b2746c4a71cc3108c22e4e59894e108c8874c8f86b20a9c1119357109e07048144ab1880e0f32556c3552751291e1898363148e45b2530c653252d29362a190b92965291e4468761072d251e077812b243924464888328928b4fac87c4911a24a45b20d7c751289606ba405c4990a8649fca5947e7a1ae52ca2f6c14f03450dbe1119398835f06bc4fb880b0ea20dbc2f689110dbe189c3638945128e1c041ae943322fa243c25d87e692232aa4a168fa114b917b6405875106de2c642f68aa91632182c2db850d0d7e1b241ae82a512222616436887292231fec424857d21d21bd22f6c60b0b6e143435f898522d90dbe3a8836f0bda189c36384bd0e020d7479a890f0fcf1b7c28682930fce26bc1a18289262e3982487c2a502320c7416847e78d7e16a42d885850b0e0ecc98581b309aa208c3de865f14c2086c14183430c2208ea32fc64f0b3d17b6286875106de189c36384bd0d7e0d747d086fd05260d9410d82830c7617b432f83131222243c52383430c22395c64187e70e6e408c893851d1cbd17b62d485b10b0a161c98581c3273e2ab4a168a6086df1d441b7835d0bda1d424c2c88910ba21ce14193f68bdb12f428686c9054a17b44f9465f8dea2224441888d10ba3f4c3b0865b0cbe0e6c2ee85590a3d17b635f85b70c1617b437a830f059e3a3416845ed9112220c425881f0afa135c0d9810f05a90dbe25e850d06de0d742f6436f897a143435f8aab06c60a7c369831322da086c1418889110622044468f8b1fa63cf49ec87c90ec24d141b785e705ca0e6c8ee851e8bdb1afc2db860b050618ec32d886d0ff641d20d7c873035d137e20483cc835f202c510850d105a1d4438086bf035e0d944c282930bda281c4dd856d0d8e189c329834304f60d749248e571cba4bec39b88912502137c24449858a1a1c0435f862f06be42cc2f641af8a1a20b420c87510d7e26148c48293191e2ac4526827b068618741ae865304360d9431386c70dfa397472c918707ca43f498a915f273e4bac0a881af05a139666418acb24b61b443208e5910c63c9c44487c30dd616441394c8f8a1a1afc1b1829f0da60c4c6478eb382aa055c8b745ed897a1bf45158eb304360ee42f6854309aa19045038823207e28ca8c4cfa1130945be25e86bf06c60a7c369916d1106220440f93d90f92518426b85690ad60b8c17280451e9d2b16a2a811e930b12f428686fd0d7e2614562821b0772439c2f684d50a8619044118ab1159640fe4259481230d261628684bd0d7e0d8c14f86d3062645b46478883110205540ab881f27b21f24a3084d70aca15a42b582e5130a3d3e3ab812b207d17b620c84bd0aca18541dc949b0bd921ce7a788729fdb12eca2e4873901621cc14989b506860a24286849d0ea20d7472e91331cb521ce35f860f0a1a127420c903d24be21ca7a7c80b0ea21c04317835f1e9e3fb454b8a1d21671b1c79a503d85064fe254bc50d0d7e48f42db8a9710961a4444486ea9fdb202c7a787511f421274286860f0d7e0a0c31d865d27fe21b455e884922d93d3e24e850d0ea20d7c30786bf08324a74439c6fd06ca) (ReplayFast.packedGroup 6 0xc4c1b181d3053e046c3698b6118a645549258a7a80f70c4c1b181d3053e046c369807b20b241c45c28b6f0fb62da43e6884905c6525c9cb407b83a6046c10d8b750dfe25d44b9897106260d8c14f86fd0da60b641a1944b14f62c5c00293ff18a61b245ab915516c2159480e86150ede2da425d84c30982192437086b705520aac94e8945166601eca23944111021f3c0e85155859616a42e2915516d11dbe0e9811b04360c4c1b1829f0dfa1b4c16c8565203a18543b7938516d251040e6864916664f0494951a9868a46a291dd47920d148c620c886298a7074c08d8b750e9e314a90cc6bb22da220c8d4cf3d0eb63e7c2ef870a98a70d6c629519f8ada51fa7b8c7031ee146061b69230a1db1b148cf4e8d8c463a327dbc6c51f6d2a1636293b690ff14ec1ab8165067a1a94542887ea1d3011485f47338e0a1cca871c06f0bad0cb62d6832d21b93fd6311867c9d6748ec86e4c538236074c5b7942d14f52e1614f94b520e12dfe20684b296cf18bc9ca465f8db6197a5a9c4a7090d2d4684e93ee96232c4488d4b4f8d9214ec1ae939e958b0ee45624b398b5a434491d9060962316b44c54ac5892a4d3a542c5f30e4529ce42e89a694b7182c2db926d24be269a3cdc6350b621e6a523d01720e1269e31c84990cb1262e871906092c7446c93893ac922343b483048f98162095a43bc6270d8e211e28686bf1042212429747c9946e16c451e457d8a1a12f435f93d90af91e6e93990608edb1f943c881108afb1db4441881d0a5f5254830421f825615fa08dc52f02360b6410f864b24ea0c841bc421f843e0d142be8a25043e046c29787450c420d048c0452f83a6087c1a2852f148915fe07791a88a5f14bc08d86210a76112a297c57d03a6289a08dc2d90a5e046c2bf87510a1a53bc2be821f11161d7c3cd832121d11e6e1a2875116722dfc24c81210a8215723b1cf3d0b13086c193457f823614bc0e9857f0a1a53bc10f888911160d141a1885d0ebe2e9c5a78a95093215742a085890a72158c59783910de7183c7fa4589868226a44d38431099608840e0884f165e50944238b988aff046c0e9857d043e0d145c2411b8a5e074c2be850d29de087c445834106861d7c2bf811b0b1214ec38f45898b1204842a0855d09320d6c534458986b62a0208dc1d30afa087c2c4853b043e0d040e9831306c614bc2be94ef0b120d0c2bf829f0da622043e482e3039a0b9408d854d131610c426286dd26761404283873508060f9c28b94450b4116261a08343035e15fe3a78fa10b1114be29787512156087c1a2852f03a62912297c36303a61b4c14f94ef11063cf4834857d043e0d04297857f0a7642ac2c4c35b150915fe14f86d306c653bc441821f068214bc29d8533835e1d3a10fc57d053e1b4c1b1831329de22043e482e511063cf428686bf148e2444193812d043e47c2297c71f1e7a1afc37e874f035e10b42a7852f0a6612ec0a9943510ed15f6a7788830a1a0c4c35f86d3053e3acca5e45618dc25372196d23b0af9074e36994b7114e2124a77858929c20cb488c88a70f9a0dc414f86d30626229479e906903a60ba47e988490e4a400429d8a7311f2296ca7185450832148c34584c30982055c0e8432d8d9216220e9c5890c5e22947e988a70f9a0dc439286d3053e4ffca2a93590e9e074c34586bd0d7e0c4c172811b065a2c3ca718b50865b229c42482cb226a50942d48675261600741d486f3289e1424355850283a7229c42494ef114e21242c493ff08aa1c9431794550e9e1b4ca70857f11524d64189916d272e16a43e68371053e0b8c0e68ac503e20b9409883fd0caa08b417488ab0ebe229479e884b0dfa15143b1832d0982130c0ab811f0f361e543cc87b1107246dc0e990dd0ac2505c58841d383e2258c0e94ac596a24374a0b8b528aff0b2c2d486750dda0c3ca6045618c2a15fc62981a10ac1074e0e985be8b1316241a2921892db0e941e3458986e20a7c2c486bd114e21243e688a910a61b4c18994ef24624e5c1718ac5292e2db22c4c29f06e2229c4528f3d109253c483488a710921f34454885d0da60b64a778a7912da25bc18983c305960b8ca1285a903aa00a4a72858916cd53c63698b5f06263cb635f8f2ca9df143435f916ca9db151c50554eb8c9a122a798cf31230d53a634a90a6a9cf1274307865ca9cb2c549228b6c8ac3127c2b04433910622043ad8f23086545ae326916a85d3011402182e8a8ef1864a3b4ac5a75a2d9a0e9c1d30ead1c7e364871e83a31b4c17182e50dde07440988ac4a4db1af49364b0789321274583522d8a8e3fba397c6430a8e48b2196c32d0bca17ac397548b8c92522a2bec6bd0c2a15f21adc62f06b5486636986bb2431538e2a290a6a9c30d0414f86d323d1537e34a85249e73151c79c54dd87ca141a90cc29f06e24862126c241049a181a2d1c6490b45536e2e386e10c920f7c2cf54d993b6535e8c389e2a77b109c29c93bca9ab1314a1953f9a7f241d2a69c2230521534639b81651f9d533e30f8a4b8d96292aa66d38f2201532e0878100a993086c38854c78c921b842e2859ea98b3ea488d52938dc24a4aa61c6250cf91c463888326a8931924a2454c1839252a2a5fc20d1efd44663169118a97b3f4c25e85250bce4f622c4c6e10b1152ee1f083b08b131714324861f21f2))))) (q (q (q (ReplayFast.packedGroup 6 0x147c2d485eb28552b66003860b20152afe5218abf14121b243a890aa957f001c52f8613147618e424c911b11362174141865c957b1a8c8954a87897a4a0a53ec54d2865297e3648a4094a71bdc2b294411136446a515c4bd0c264a0a46cc4bd11b127ce5988499207923662a19282800f001c3658a2c905f20bc884432b868a516480b9208800f1b2c5089273000e191436788d91f5e22943ad92290c1a18242ef91830d7222ac3af88a91f16143421986ef20c20cac2d486cb0d3a28ac7c68493157d23661b68006907f1ae435191068edb169c2cf90f903b6175a1d0c4050416175a1cdc3450e19001e1cd800707421b2c2a68a1c8e131834914439b8eda1b2c4f086b90d9649cc1d08007065640ac1cd8a1d06c21a8c1a2870d1136224c7a98345290e1bdc501821b0c8e5164a3b815313e6109c29b439b87420cac00386cb143a1cf43648751085a461c339911084eb054ca2c40078eda143419583a10c9e1b2c41f902b000e2934351869d04e9001e3b692730d96001c1cd4275a5fe280c1f2856105fa169a003c6b924e6143438483a1065620fc39e864f0d921d4432a800704e920fe28692730d721504947883f0e13224c7f88708907f1b2c939876d07370e6c8c1476da4e61db444992290c121ae488490f70d3a0cac1d0864f28e61b2c46c89f3191e26da3b6c32b0742193c36586a30d3a3fc43b68541252e20fca599277140520fe9c290748edb3fc4286927307421b2c35c8a530eda40642af883f107a21243ad916d22122af4a328a7c8edb143493986cb0d722874384c4bd21861c242908f1f0a3e20f444c84210aba208426a84d707e603c4099876d0779294e1d0897b8a9a4e124bcc65124ed24c684e81c527a51cbea008f8f21ed0e6e1a289e086570cac1cd83a18d9628c21cdc6cb24e60cac52f86410da21ae41cd92cb0da24074320850d125e24c4579836d250e4124219916f114a2b643778a530eb60c3c8c18341071e4ef42a0910c87371b2c939832b14be1b4480e850d0d724a1c45388a510921d6c37790f72452460c884860907420e6c4bd8979163229f41c78c8f0e5e193459a43a18d4a1a8c1d04a5f8d721a945c686cf0c8a0db480e92cb22de2ddc4f19421150d22362a0943291170e3432d481f806200d426d43a1a84244ac52f439b96ee49ec5bc432ba4e61b2c36486b90d3a41743a886550c9614349ac80070736067c13a90c320e6220c8c1838f0dde1b445144275833e068425e850d24e61b2c36486b90d3a15042a1874106560d84a77888911063e2c40f875b225e135c914918301e2177c2ec839102224db413a439b8a1a1d4432590190a821d041b08843065653bc18988891106222c44688530eb61d7c3b090f70ac60e6c951849304ee19fc2d4907b14510cae9a789e0800f12f428686f706ca086c1a283a12306226c44c8893113e20844248f530ec2518426b84d5290e0c9c19580f10d26147483086ef07ee0c5418b81110f1a20643fb85bf0c82218c30c83bd000e3e240d0828107314d6682e850d24e61b243a8864b0d961ae4351935906ca086c1a291831132224c44e889f104221247a9875f0ec20c9c19586990d260a8c0a9946109ae135483086ef07ee16a418a83172676210c2af856307321504249827726ea19fca4e8a7ca6b34d6483a5395a1fa1cdc9c2c6a50d460d3c0b2833d0c0a14da9acd05d0d96278446c88db21fa0d3ca68534fa52e273283ac6cb1439417693986cb0d7241749a78a2b143a192c83a534f8a1a49ec514533b834204443c3878d0f3e3e24001815aa0bb143493986cb0d721a7482e934f26760d941d0534f8a82150c0908f9d16754cee28692730d961ae480c819f20e648a43068a2aa0bb143435c869d0c9641747fc83610a82430c80c883d1106067c2ae8493074241cc91491830c120e3ca1f867aa0e712f444c889310423fc426b85211e4a03c4088808320e61e1a1d0d0c3107a157480c819f226212f410d83452306226444988211fe23d4c26b84d51e4a0c9c079811107e60e843c687f707794bfe4f0811b13994b2e1b383451f5e3ea48c152a38c46189452f529d8236278a93dc6d10c1a16c493d5293a82a3ed2939c6cb0d9228ba938c6430a921c9a5b1d29f09152d6e5ad8b6b0b5a2d8a3c7c78f25952d7e5b68b710b6e2d7a266c89b10ba133292fc5b10b562e52928cf1f24a243b2886c6c30a1a1b3c886524b8a723cea913c653090d46a67d891910e5620d434894e2a2ab024ca0c510381ce0a6a7ddcfbb207941c620792fe912b1264306855d112a3e6282cc75b2235412e3678726a077101c913501d8a8a3cca7fecf23250d0f761ee84889e3b109c9fa4c538cfe1a0c310874a970b06b40ef4b5783d640ea4bac0dd26a24a8c05f4971881200f402480dd205925167408d8509a239aa3b5c13701e21daa482c4e9091121fe3a5867c8fd312f426a47db91322124a7747cb8846129c22c476f90fe14ec78e436380221e940ac42e9894e19347fe42e5a792414488d42e3908215720e8d04b25dd01ee03d86bb0e0e0b64190837b03a60a7c08d86d306c60c4c1a2923b235248643e587e911060ba417282e3072e0e549cb812d01a607b42d483fd03a219543b789050ece4ebc5c291028edf0b2c3b747cf81de4b323b7d3af16c107469f6874906b23ab203dc07b0d7a) (ReplayFast.packedGroup 6 0x1b2435c874b05d220fc50d459d84020a6226dc41d09b62c6457844dba77e12fe7ad8a7a835b1a8ca1980071db6184c13185ad04ea06b45b49229113a1d7c44c8849104214342ce85b7173a188c4cc899d084e16ec2dc86b90a82157424980d516ee14a422c83b3269a135426d8139097e42622cec263000e09d42d681ad16d23b6c30986a30a1a48a444e875f111a157a0d6c6a32246054c13a8263000e16dc34e85a9035a167c3248edb0c261a8c895832b160106b613180070b6e09d40d68a3e87c7461c5a441ad8d964a7c2138623218a1a742d4905b084e1a7c311859d035a013c76d82750d46124c1f1901712e6297a80bc0070c26098c351850d245222743af8f1d911a157276dc2750d922912529c0dd224927c600386132236226c4068ac4907f289c46c8a0c8ebb1d7413a89fc8ebb27bc76d89f1000e184c3ae826313b2446c44c889310923d4c78e902b06c2086c5298345064e27b4349883e9e3b1ae42a08a870aa227b24f8c00704c61d7476d8b9f1126184c37b85650d4627644f8854d0656086c0a98537082a10b47ed864713d93b6e36489fa8ebb1b244fd827513fa001c4f7875d1e3a40ac2a0911b11263fc476d85209e3b27bc003826306ee2aa2776c6a30d3a15444bc4aa9a236226442494ef13891d76003826313de1d741bb897b15521f6e3ed911a8ebb27bc87e875c9db7054c8b9475d800e184c35c902b0a8227c49818a8713d909d678e82750a821b243ae8edb270a27a276dc75d04ea1b24a7683671dda1d743648edb146d3bb613a85410d463ff2437c5ad10dd36b61dc84db1dda04d4275857f1b593ff68c3926f295e15827a2c8a71092418276dc2750a82098c00385ad1db53c7613a85451e393b6e36786b90d461a7476d4f1d8d92289435c80071e3a287c309836d1fc93c7635c800704c63c747fe8a211e8a26d431288d311ae184c367864906da19149439101114a0d143ad89df21ee323c4f84f4584c61b3c35c8f452211404635c86a3230e49bc2d48509216d3ff630985b722363f5e31b86cf11362264449885d10923c8c32d86ed070e1fb27cad23d1f1f414487b4f1d84c61b3c0038f1d1f1b1b2450c4f459ffa224a78ed4c5250d3b6e8df8fe1079e229c27e88492209222e42e888a974b16e4374855d0abe03542524b718eb648a25aac84920a92c6e7f8910a896b52cc25a927095e7185c7ad4abd87c2121a29ac1650a6a5212545c37d060909d613a875d800e53149ed826284eb098c3678275114e4a1a13ac2630d922864286827513d21b3c003869d1092418493685a90b5a28f451b905b039a4a1c8c3875d114a282c4df8fd329664efc0b28a2484eb098c3678725000e1b2435c869d0642074c13a88a7114a21243ad874b14e228644ea850d06ce1bbc187837d1db63e0c2738ee094e30d1483c4a5f82be448a13ac2630d9e0d9c395426394be001c5b882630c261ae48088a5f000e2dc483c88931e463d1c13a89e68bcb0d9c2f2427596e215042a293851445098e1a08a5f16e209d4003861304c61b2435c86a10d3e0d243a58ba51e3a2af453b8a831fae2afc80e8a7114ca1b543268623094e108c83e82e91516083c1f2897509152af652f8b7104c61a8434f911504460d8455e8b550a8a2bcc8d4935f16252af65b88abd15e6288a55eca5f000e184c91488931fe2226c406884b0446098c31286a10d3e19349af8f77157a105484f8b1a9e3b297c5b880070c261a94a1090fd270a29dc1b08541245219147d4872c974b297c1a289e6973f184c9144b778d46448a5b8c27514852dae1b58fe113c52d962b083e5222246ac0928fe696973c9441a919095e7297c00386130d722bcc5048a87142d2bce2a48a08957b18949df8f7702a610549f045e58e5a1cac2f291d084eb285c52f8007157a0d1483c88931ea609d40038a5f0c262bcc55e834520f2226c511880d1e6e3c745048ac513f12af655e89e715e6288c0b286a3169610b45044b4b8a6e153c5044abd942e2af44f34b3182a63c7255ec00714be184c88d889b101a2b1457989f9157a288a579c00714be184c37b856515e610745988b4b15da150c88d889b11263d6c7f88a7728d6148a5a5caf314be001c30986b911b12cc65798a5f000e184c37b85650d720d14385889b1633086ca204af39412297c13180070d961ae450b8abf13f215440574abfa2362264410889b101a12f41dc913126ba155426a49f3a19641da057c4a7084619348408487015e4a7c74644d9897a0ee426c45eb81e20a8c7d2426384c62afc00386c916322dc45b58b550c6e2bcc59886d516ca17ac30989f320b221aa598c0070d922dc4a628fae9633098c5118b190a821a8ca198a3b14be001c30992291136212c5988a09000e27e42f58fb7166b16ac51a4b31957e151c58cc6c91482001c51d860b24522afc51d863711263c8c3968af386da2afa2f5c651085a1b2c351869d0a9652b41f2911124de46ac206876c84c728ec55f8545142e098c55f8637218622947a24263957e1be400385650d922dc45d2860b0c6e15142f58b4b083a1264a5988330fae2174131886295b3182c1dc84191e3e12747ca45eb957e1b242a28ba50c6e17ac5cf900f1152217456c45eb8ca22afc3648545174a001c3058b71097a1a745d28637212e0db439688a9114a3e2c42e8fd310e6)) (q (ReplayFast.packedGroup 6 0x1bbc3a9831710490ba61748f9c85cf1d744fa40f384ea003413180070d961b2435c80f305ce184c88d8a87099a2262173c37706c2143487382e713f6282c2a883e30ea204848558b4687c702bc50542e9815e1d42173c4bd0a1a52cc5268831106e3fc44108849203e20ec26a84d7215204cc2a789e90f1a17ac08840f384ea0f8ca598837203e20cc20e86b9000e28ac17380f30d261bec00686c90dea0ba44df946513d250747d246f584ea098c28683e3149a52cc7f8883b215212f435c82e71042135c09980071456135442486c901e204443c6854f81aa23b499285bb062a1bd21f1c2e704ea098c00386b907c6133628684bd104213541db84d71092439c309911b251e430c4498133107a21ac7f890a90a42147c06a80f10bc604443c68801094a16dc32d83930de90f8e36484cc85cf09d400680070d9220c444c94b3173e4c0c50540f384c61ae413a850d10921bbc00390610b5a16a437d8565097a21e441084d701e649b436482e707c61336505930300190f8e28684bd09ae04d487390c3107a205c5d242e78d3a1a94187830704ea003400386c90d7228ac51b865f09ee40aa13ac3e3000e3e3430986f704ea003413185650d721a8c88d889b1132214c42489dd0e8e0b9c50986d10dd614242a785510999153e56b83cf0b250b9e13a8f8d05ce0f8c00382632236285444c88490d7227740068747272e272446688cf1136184c37b85650d46153c3b689ff215615443398b648edb09d47c683e3000e446c4ee889b0c261bdc2b28b188e8f446c44d86130dee15942d485ad1426153e8c384cd963227fa1f1c74707c63e3426680070c2615944f789ff0a9e29c23a3c6a3001a29f4507465986b223e22a7c1ad112514461a29218899b0f8c50782631f1a001c309800d0d46153c216853702a60caa1f1c27513b90b9e7c680072236001c13182e71f190f7e19a929884eb1b2450c800704c600341a78275272a40a43529421270a0f7c149902514ea4f3c52442758d961b2413a83e316da2d7c3a8800d0d9218ec003860b04c61ae48598ab90da60a0c189926087c709d41318007142a446c173c5b7099909d650786c914320b9c006864b04ea001c88d88931fe20d3c1ef91a102a6148c20e855113fd0f7e4e4800d069e01a4003826322362264424864b0d720c4c9cb90dd0b5220bc4678a131366197c7768625222a0f7c647873707c50b9e006864b252e272400682630d921a743a08361000e446c44c88490d720c4c4b1939722da16a42848a1304c61b4c003911b11321f34351869d20b6073498b82e684eb00342a092970a82098c00386a30d3a150c4e489ff12c625e4509400d84ea003450d446d81e24cea174c56515e506b637e94a4801b09d43648a45000e2e7c2368275147e18ec0038613035a226c42e89a704c60ba43698691107e06b444c88491042226c42e884b08da001c35c8511001a143432c400d8a1a0032288c51128fa1bd232cc2750d961b2434e8047133a24944ae83e5230e19448d5876d0e8e43aa006c6130cb6196406b93c903e615ec1db8033264a1d9c3c687b11f8a06dc26b800d02210ba60d686b905d2098a41fc0070dce098a236c1ad000e3b6c20b80071db611b413a82630eba2c9c373c6d11621136e7db884b111214348308691216d11b613a86c9148a098c23686e70766143400384db0c0a188c0d686b90d46184c2cf9229113a1d7c26c84931e391b9e0d680070d723b6c30991d3245111b613a8a2704ea001c36486e708da0d0425e8a450c264934506446d8dce136c30285fb0d921d2c25386230d961a8434f846d0d024a7ca2644d989b2116226dc4db0dcf06b413a8263000e1b2435c8a450b3f1434309922911362264425882110924f2483086f503661a4418794cb09ad136e3648275148a001c0d6834120f2226442486a104ea098c83086d109b63dc43248a3889b71ae400386130d421a7c9af8275107d13660c8845c88db188c25384231d1a064422c44458e961a0220bcf8f1f6d0ba65aa88988463262c91441ad84c6001c2db827504623b6c0d68b2b0b5a2e745b785a9230e27c45a4423184ea1ae400382631db60ba40d6859f0eba105c1188543228108c635c800704c609d476d82e9035a167c3ae82310aca1bdc309911b1136105c0a984da882f001c0d686b904c609d476d82e90b3e1d7411885a9230e2cca118c6130dee16ec2dc85a90aca12f41dc90f70e5e226c44c8893109620344108ff121da1b9c9ae844509b21354a308f1f01f2034403f8137082e04443c691870eee257404d846d0462503a2cfc5bb0b5a16e4593899d13322da420bc3b9097a184c87b872f11362264425880d10421b9c9ae844509b2135407c80d1026e4262174c1ad000e3b6c30982630b5a09d435c86a305d22c9c5be8b69077248a444d8899101a20844248ac5269a2d148bd842d0a964d22174c6c905d21d2c1318edb035a1d7413a914911361a7432485a90b3e105c00344bf868a2bc220bc6490c261bdc2d48565230e0f7c599841707c6189425f43e38cf619f407584b285d31b2c34e86490b52167c94f81ad0eba001c76d861304c61ae41dc850d245222644108849269a36b4364874a835b06b40038edb04c616b42db85a904ea0ba45198b6f17022e7c4498ff129660f8a174c5a9035a001c76d861304ea) (ReplayFast.packedGroup 6 0x2e6620392b0970329cc2d485f10bee19ec35386b10d661a841a0831d275601e420684010a05263e53985a90be217dc3a5867b041a15b42b78573171a263c67c859103c231fa4c7c56d1322263c075820d080240cc81692c296fb15b44c8898f0bee17f435985f1068a4d5c57f4b778ada28c25b9c99f0b5a26925b6cb690b5a2dca5afd06f20f12d569aa833c96a715b42b78b99174616b45d44b518ade15cc7ff91ea96934b1c61a4b47a5ce30fa5a2c5ff0be2096c1468fd896734f9c5cc4b3198ca08d45e740a98bfa17c40544b118ae615c45884a738e9e29ca595c71719212bce2f886a1030a061c3914a738ada15bc2e68a7315e63462593c18708b12c966338c97046a2f4258cc56d0ade01c403785d095e715bc5794b1182be4032579caf30b6e16ac5d04af38ada15bc9f18b9695af1acc35082d2958b4d5c1be4abf84ba05fc55ccbb7187e30ec1c68c38849315b42b982491523081c0e542cd989e0b3461c4a8799a232b41c78c5094e729cc580856d172615bc5ce85f1147616b4548874f251529ce5438ab914e60d743a64a738ada2e4c2b78a7317392ae62b6856f0b992aa6630857919d1117e22f83ca83a3310c5e18c25019a04cc0e84a918e92467a543ca870ada2e4c2b78b9d147616b42e68ccc950f0d0c1a28a91000a2e9a53ec103164929ce51d85ad1a3129c632883e52719297e207868494b717d42fd867c949b001c515d3ab22e127d6073903493e3103481749a78c3648224c5ce151e0a156478a497b9c2a3c442ad8f0492f31b3c2a286bf0a1a2c6c9444963868a1c3a4aed41f1e9124967808d6b08d63bda488c6bb24f523e62629290902f1b74262881691bf194c211849091a7403c4f148cd8c9a013c0248423201122363688f2a9117190c825487b8c26403c2d58a731151218632786db28e520fe32685f308f619ea243c403081a121a417c6bb0c1a18dc367882f107e0e041c19260907f20bc35d860d0c6e1b3c3f68ebd111622a2417c60d0d763f5c90448258076392a40fc215203520463688b3887bf27941ef8810902f012c0278506902328fc2a393b1140d1c7e86080b887bf2794408854111c2237c1ef871e902327940b28710900f0e441c58eac8fcf0b7c0eb47cd81f645723b6c04f26410dd61ba89d28ebb288c2a28a428e8f18bc391471f82ca5212388d3f50bf249d237ac4c5293517ae32285ea8de7453c38646cb9fc23f0c43d46c98e06522429b46b9800e1c0c262854d0dba3f449fa469786ba1c7a348c27d0de502a605484608bb71a54344868f0d2e176a342c56f0ada174a2f5c8110bd61a348f345eb9f5e1a1c40845e58c1a1c2a2d0c62128a9167e41a88ab106e407c2f2457b8416072a2b1c2cf0a9f080c8e444cd800e0b541688209227d126e10a827b10c111b636a868484e309c47a0441f8e06514220dc343064d0ed632a874e85d31a64348868b068a0d9c9c794cd27261c2a173c007007600e41694275800e48d408b91e11e99098e7be85a7074216820d6c5591d9903ce2e28fdd16a21682006c11b13a9001e13a8263000e0ba43ed800704c609d41748b9f11362174373861301e6003435c93cd13a20b9c20d8abf11b206b455442e7801a03cc003826304ea0ba45cf889b10ba4f344e882e7270a0ed220dc0f313950b9e2a6855105cd0ed61bc83e326060b9a174c27504c60ba408d80f30769105e2118b5285d303cc17483b58d922752174c00704c609d41da86c905d227a21f1c64b06f249d21dac6d30b5a24449d642e9876a0ba41318275001a1b244bd8a25076f1f9ca7743b581e600343648eed146d0ba63648a0a85cf2e7c4498ff1139652cc4e341ad938e40fc4e7415793be046c4e540f9808a2d5a079c15701e6098c13a850d001a001c364869d035a03e451292750c96193c51e8a370da2296a07cc15701f21a74364800d0a9a1d0207cc00704c609d4373800d01e6055c35c88d3143e03e48b9834f02c205742cf82b30b524fac32f40f993be0d9407c41ad835a4c0c50041ada72252ac1da415781e609d40068263000e1b2c36486b90d461a741b0837701f228942a681ad14160ba47fe89fb02ae28da0d6c6c9001a09d44f4854d000e1a8c0d6861505cd06b62a68565035a201c56282e6835b06b4173d43313f503e61f18417000e098c13a86e70c262e7c44d880d158a0b9c35c86a30656054c8918b9f1136159437b86130c8e086c431841b083e143444c8821103e212c1db889d0ebe224c7a9884911aa0d142c486990d2603e415084d70dd61bbc3ab85bb026a1d94236849b0ac5105e003826304ea1b9c3098b9f1136203456282e7001a1a8c53e89de87c7001c1318275173e224c7a9889910421b9c309850d001a1b2c36486b90d3a133417383b9082e0f8c26a85a906821a642c494d8899b13344ed8a0116620caa266c55105d10ede1db85b90af50f8e5cf8899109220841dc917b2699055e2d684da81e709d40068263000e1b2434e80f30a82150c0ab902b241a0ed650586e71409055e00680f30a82150c13a84bd04c6143400386cb0d921ae434e836106ee055c50582e913f642dc80885ad146d055e13a84bd04c6143400680070d961b2435c869d0c261b9c55f911b1132224c41088491ea6135426b9461076a0b9c17489db11920d1410d85eb06561c440ab86930542))) (q (q (ReplayFast.packedGroup 6 0x1a048ad899d8422297a182c20f0d0906d60358005133a2c5c0da8a730be21a8418286790e3a1c6c0c7903515ad0c160358005133a06d4182829096632a241a18afe860b29cc2d485f10bee19ec0358005133a2c5c35386b30d420834100830516621c8c1ab837c96631acc3508717059d2c5e2b68573152126762d4806b14e617dc2f8867d133a2c5c5958717165f15bc0028b730ada15c429e8ba716da0f2c1dc8c89178608dc65a4b178be201ac35085f70b5229cc33f867d133a2c5c2b6856f0ae21c5c2298ba7030e2db41e583b91912310c54ac391196926760358a730b5217c42fb867d0d661a8454a899d16561c5c0c682d4965701ac2f886a1162f0d743914a958ada01ac0da80050ae6072c039820903460d7455c499d8bee17c42d48a7300d619f4483c0050ada2a244838c55176a08dc62c871718c1241e002856d1512241c5dc8233177e1c5c5e54907846a08e45958c84836b01ac53985f70ada17c42b7807100de174c0da89070cfe039425780e9146215b42b88071078e15cc002806f039615bc5b98b49133a0e4454a835d18b12a562bc8ba4920f01c42b7856d00de174c2b9806b000a072c53985f70bfa17c407180eb0cf62ddc5b992b125362e9c5548717088a15e45e182391969111662e8bb50876316a0dac0710ade15b403785d300d600145398a95088a2a2448385f70be206d254ac0710ade15b403785d300d6001453985f70be22a4c54a81b58cfe06d46494a9580e215bc2b6806f0ba6241a222c0710ade15b403785d3088a241e07380eb189e01c42b7856d00de174c97d8cfe888b1af4038856f0ada01bc2e9806b000a29cc2fb85f10cfe324c25781b514ce136c53d41b58ada15cc03780e503962cc2035c74b00d606d468c406b920e01ac539856d0ade15cc10885d314be104422291b517aa1acc3508f65255911161088a5f0bee17c42224a8b806e17fc3598d6f067a306c05381171f81241e03585ff0ada17c42b7857306362a2c16181cb057e0974483930f1529241e58b85730ada01ac483831b1516072c15f81b3061e06d42b78ccd068a2df44f18bb116052a562b6856f152a174a58bc06b120e2a2c16181b50ade2c141b28b2f261e2c5a597c2d917fe3374178894718252c5e2b9856d00d60c6c54581cb14e60afc2f885ff04ba0c744d4898f058615bc54aca5f17aa104458b4a8b80d6241c18d81b50bfa15b42f8856f15162edc1608c190ba6297c205845d183a2a545828b2f06862efc65a843b197930762fe85f108ba15b42b78c1b18b22efc65a8cbd0876299c11a8c8517aa334260dc3450692295a60ccbcf18ca333411c8a95068a295a5dbc06b036a2edc3a5856f0d4230649028d18983315b42b7840925b634625dbc06b063606d42b6856f176e1d2c68c840b0ba52ede3a5806b063606d458b8a5f1a312c5e2fe85f108ba340c5e88cef13222c5a545c5ff0be20d6412f4991a56e3002483c06b036a29cc48380710bfe15b42f8856f25b62f3c4c88a8b051e44f2545c5ff151652124c8c06f0ada15cc11681cb18ca08e41a78ccc920f01ac0da8a73120e08b481a827b0bee15b42f8856f192608442e9840f0889241e2ff85f1132200ec82b8906932327040da85ff0ada17c41a693bf04be06cc4c8935497633acc9e4499193220b944d44b1788762c5a5a2cbb3187208d461a40678ae615c4033949e958b097c545c909120e4d52529c1cb057e09720b7cc1b183a0e4c60b406b80d605bc3a5915a8fa32ae40c792a6849f306460d8235176105be03581b514e6093c0b78c4f0cea31420b7c16f071e32ac33a8cac849f1f441a9824e90ff1044342424f8d661a9c53987d110fe093c5a28a8a8fa321fc3e886a70d661a841a782e705a605d408b818b012e294c545406b8ade15cc5628fff00d505be666867519a101ae56280e70fa21a9c2fb85fd0bfe1acc2f8830500d605bc1be829125e24d5a0b7c0e702de4e041be406b8bfe01ac1be935529092ea610281e0970301c40378684958b1d2c53986a70bee1acc2f8868101d22b141848b538282068a562c5f70ada17c42b786810cfa103c10285d2957f32446308235179521fe01d87d10d4e17dc2fe86b30ada17c42b9887f040e072c7ec8ac5060921fe35986a110fe0b440da85ff0ada17c42b98b53157e15ea5a9ccab19260e34666487f94e617dc2b685f10ae609241ac857b10fd268e01d85ff0be209740e280e500f1267662a8579191126661a49442931f15b42b9803b040e40dc0e545b98ade15cc7ff41b5836a2dda18bc7b119b106d64c787d116a629cc16c86a70d6615bc30986c1170209dc5d48999133a2e842dc85bb176e4ba41a092091136227c3de876113460a341008b73060a510c10a836104762d7c1cc8579036a1ba418b80cd0ece1edc0eb8c73274231e24d1c56f17522e8453985a9131e268c5c08b530fa22d445db85f70be21d2c33d8ad7257e03ac09f9322976f15bc4d185f70bfa1acc2b685f10ae6092410381cb176e0d149ab89e2976f1d2c6684ba98b5a290a5c0cb8114e5268e4cd85ad13452e9ea498b2c974b08d45e14b818b5217c42fb887e96e72a4c2d68a8c931f16a42f88a730bee21fc5a9874b131e15bc5b98a730b5217c42fb867b01d608342ff8ba519a20d145c082f122ea278c2d68b02974b0924633857919de) (ReplayFast.packedGroup 6 0x4e1788cd505b21ed4018856d0ae6263c562801319da029459380bf034e316c01d820903960afc88a8cb516322f6406480c516612c66025856f14fa309419189e30b2213dc67140bf84de075c5ec8591017e12146714013931e0bc466a8143008a08441378bd904ca02ec6448013010a4bf45e183e916321d92598cbc3236a3222562c1ed03e232245628cec931f050c025856d0ade01c459881eb03da07c462d8c8919da263c86f4b31818601c4022856d0ade1d94597c0a525b633b22dec2d90f2a16f2595c2f505b216f62de8c0c964f01140f88764963303440628ce517b2012463749a98ada15bc1f480a5135233b2052c0a507e22b4e2758ce2959f1acc350824905a12b162b6856f17aa33ba53dc5fd0be22c9c8ec49a9841e19d42e849738266044249fcb17045a026a491c4bf14e632841c98c88914708e48db487b970e2fe464e465b840a297a222c5ad0b5628ea035c54710f5019e035836900cd01ae03589d680cf1114033806b127e248c49385f10d420d0438e8ac515a511160338cd100ce01ac670834f06f5019e035856f127e2b342b68ac9088a16a4451834113522b4c30990791136217403382770cea196c56747d197d60e4c5f440678bfe17c4035856d127e2b244d48ad3088a16a4451834120f2226c42593c903661f4412d8067030a064495347d180d615b449f8ac913522b4c22285a911460d0483c889b10964f240d980670d661a844b982d303021f424d4c35d114525ce33a89a891471114035893f0ada019c35985730d42228c56980050af60b3a451c5a900d615b456482e5036629ea222c06b0ade24fc566856d159211142d68ad0888b01ac49f844515a600141ae806719561acc3508ccd071a25cc1674445927e2c64222806b0ada2b2403386b30d42228a58cc06b127e248c4938ccd158b0d1438d8aa4951b2d046204a7b80ce4ba2539c56f0ae608040f14a4f807215cc2b8808d01fa00aa4d4cb1927c9266e2b78573040a078a32dc6350cb524fe035856f0ae6079c4cd837b18e2075449f89a919620d141a18ba3000a2a324d4c56f0ae601ac0f3899b06f631c40ea89a906ba2e8a4d4c56f00d615cc0f3899b06f631c42b681d5171a4ebc49f499b8d6617fc86a856f0ae601ac0f3899b06fe31c24cdc06b0ade29cc0ea899b26a925ce58b8c92927f07544f1406780ce01ac6e492b0920f241c1fe83fb19f5241e8e58d0a8e9315b42b892aa8d8310dc1e54287850e34620dac6130d824cf488d40a587ee0ff46734067814a0b0403381b50e9512fe2b78573254106d605285f10e2e112a033c067097e2642033c93f00cd02960338749036a01ac2fb85f1014a241c4b949a397862f242688bac920f1acc2b685730d421d2c00291e300ce1d2c03585f10d421c8c0a482c3031a4fec597890692e719f49fd8149132224fe2b6856f16da2d82052c15100d6029225fc1510e9206d403585f70be24fec33e428798fe164467c406780d6019c0bcc151014b4cac18f406780d602948dd8066814b06d403585ff0be215bc104820d040631946498c7d014a333412c8233149e075454640a5836a080c63e8045041a324c1048c6503d233b468583f5006a02942228bff09a229ec14382350ed62f3c0bc8c30888b063c68840a5836a342c67685ff0be20834104825b036a02940c58bfe814b06d41018c7d00d615bc2224067836a33b468583f5006a1d24035856f0ae6078c63e8045158a019c116893f014a12fc16082bf17fe319409b84d116ae25cc0618078897f06d4035856f02922caa052c56f00d615cc0f181b518fa24fc2ff85f1199a4bc4052814917fe13445ba871b097d24fe035856f14e502962f885ff25e217dc03c828f26ea268c12c4067958a06d459881490582333401c85730ada072c0338079127e26a2033c03900be1c6c08b8067014a3062598c1b50ae615bc03581e318fa342c6768b2b97fe11162688444958b06d468c806b0d6615b42b986a1000a072c8e487171a2129ce49381d5133d1d262b9856d14e608240e58005036a2b143a48d18958b15cc2b68a730412072c00282bf007615bc562874d165633441a28b7d0b56267c38d89e2965715b42b78b38958b15b42b78b9d172616b451d4a738e9e29ca55dd2b517c92a2e68c8cef0af2319a539ca730ade01ac2b9820d03c606d42b68d1919de319c63f8579171a07545644a899692313a539c1b50ada34646778c67192e15e41418b92927f0d042ff85f106920d14539893f18362a2c12f4a738bfe1acc2f8833d02e62b1238dc5ff0d662d52222cb6903aa2aea0dac56f00d608442b691bb0ba501ae0358a730be21a845bb81b50e3a1c6c0c48b72836b2ddc0da8a89088a136e208931500e61a12222c571036a2ddc544856d14e619cc986806b000a15cc2bd85ff0d662cac38b853d1762060c0bb8b47067a2cc426d8bb7031a11125dbca7b06862bc226dca6706862b72222c6c50772136c2228c8904662a4a5d8c6b30d420b52544cc9300d609ec002856d15262a2453d86bd09b6299c29e8d1096ef06d4035800514e617f42b685f10d422c5c5bb86750cf22edc5498a8914f61af426d850d1762299a5dbcc650d6617c4350844b06ba333416a8239031a2f3a5d8cd0b22324e8426c4ba788220c125d2c6c509b52dde2f8945500d52dce2fb85f10cfa)) (q (ReplayFast.packedGroup 6 0x15bc2e683050d01010600980410b3225ce00992b100ea45123aac359039516662b784650b3231142358a948083004c2b680410eaa4a7c622475580262e64009856d0ae24c3422f80b50bee17f42ff86b30ada15bc05f848b19ee25cc491843702da02c40c28af3184e32e419e89a90eaa2d0c4f1834714d926a659e8a6b068e2b8a3aac3fb019616ac3aa84a492e726a4491445f8ada4a7c6784041802625cc54a8b99008205fc0c1845e8083457c5cc8d0107e20102595c6b30d422b4a020cbf70d661a8402091df15a72b3c16940418062340402080b519163e040fd93a119f604dc3b48775158b15b42b883cb19fa10dc22b932d178d1f3e09587ce949f15b42b78a4e952b2e646234a4f8cee42924fac2f5097d25ce00983ed12e6312c8af8493019615b42b892b1079610dc22b8bb300fa02743bd881b094a195485c82cc92e7004c249856d0ae225cc1e589a988be06240c192b100ea01dc4d485ff1f6a3fca4d4c56d0ae6072c5d849738bfa1acc2b685730d42061c0c2817f1246443c8f2445f8bfa15b42f8857108bd248e2b685710795074639b8552817f15b494f4087a3ee026a009c01317e615bc0e8897319ce248c09f80fb09ee338c02383ef19d205dc0c78183031a309465a8c43178604ec01780cd017e4bbc09387750ed2156c6728cef010e328416182f51ec2300a4cdc6a70d62263e025804f0a051a1603180650d0925ce0e884e712473034674801317e605dc0c18c251246310a49fc04922c1248e09680f500262fcc0c7818d196a2f0c05f92ef0eea1e5c3d6811d05b20e3c4918ca118e60b0c8db8c5a910b19e46e344858ce617320e8cce9090a004c5f985bd19d6004c5f98ce70aae07422e8c049149d16f60a584ce890b3394675801317e615640e8c183188502fe1168239046e316c58b8c88802702fc0098ca1021e07e40fa8c89159e316a05fc0bf19ca004c650813503a2303407781110f1a12143d780d7110a32246398b5114e5121607780430026328409a80310f0e1e343c98f891816047416c82df133631ca0e8c013194204d40e8878d021e1acc35082d1022203c45628c2483a302fc67287af03a2035c4428c890b7231ca0e8c0bf19ca07440098ca1026a00c47c4804518e6121403b8fd8890b00c405f8ce503a2004c65081351f1201045ec804719c615bc2b883e709d61214673855519d507461fc83ed15a6339a05fc013021e1acc35082d305a22b3c64480bf17b215b41ac82671efa31ca05fc013021e1acc35082d3159e32241688ca10ada15cc06f83931886068c1ac80730395029603f80cf0135021e2b6856f03d207f40fc8ced191219dc20785d08027004c0438c43017e33a4644817d1529023603e809a810f263c05f4013817e004c3c4808d178600dc043816d188604cc08880ed01de3f040258c0c811b029400987730b7a02345ec807d03a2026a046c5bd017e004c3c480491352023449f8c430266484c088822d01da417c7e0493f8d661a847b345bd819a477c62141d1845a074205fc5bd1886004c3b98c25017e2f0c49f8c8901e21e24088805725da08b44fa493f819e24fc97645bd984a02fc5e180a500261dcc977822d127e32240e8c20d01d60a6c33c8cee817f309405f81d1191216f407880130f1204422dec14d014a039401b80130f5604dc0958ce7181a10347b9904118e6082462d8185196a08cc8db41d1814a00dc07880130f12083408881370256339c606840d208102fe61280f100261e244b98c42814b02fc63985bd1912099c5ec92f5165e2cac05f8c730b7a32240f68045014a00c45e1893f03a12cbe2de8c89017e31cc5958c4319ca099c5ec90e500e201b42ad851719cd2cae2de8c8900261eac05f8c73110a1dcc5958bc3030e33a2595c93f25da30944c7c17119d124fe2b68573045a08d48f08c5a8b7b004c3d580bf18e622143b985bd17b22cac5e1807d127e310c04d822d162e263c62d493f8b7a2f645958bc300fa004c3d580bf18e6221402280a519ca1dcc0188133127e316c99681eb0ed21e0424a80b8965715cc2b691b518b602fc63980130f561e248db822d1656021c61280f1022204cc4fa8c42965717f42f8941308b205ec0c38c2518862c6607889728b7b004c3d580bf18e622143c48049135216f46218133163200dc0428fc101da044258cc031017e31cc00987ab110a26a462d81eb014a01142de8bc3114632d453d822d03a22b160be8ce894f7037481a49a98092083400987730ada15cc01d81cb236a08b45e1921325da04ac6128a7d181916f600987ab017e31cc62d85bd1786263e4c788a31969263e0c48ce88b7b16f453d488599ca15b42b980d70196034406a8c8917b22f0c62191b514f6316c2dec22d236d02fe1018fd8814b0fa405240138f2a004c59584be8027004c606879510e102962b6856f0b79004e00980a51911004e00980c3019e03245e192f317b1004e63981ed017e33540098c73008a00c42b6856f110a1d941f48b2e910b17fc09b8ce71bee52141bc45bda5b6302a05fc143002631cc13293fb19110296677820d002631cc02280310ade22144d48ced05fe07c467381370eca030c0528ce50cf20a62052c6b30ada15cc35080d501a2310c5e191b51ec9004e63985bd05e2004c66a86a70bee1d0c1b680668027004c09b84e719cd) (q (ReplayFast.packedGroup 6 0xc9c1ca829d061e0b9a2c5c76306ca162a3b1c03b007a001c8cd861f04f601a41a4861b167224cc31d8aa110d61d6c387458b807600f48cd861f04f601a41a4861b0b161d8c91d870b123a227c1528761255e0b9a3b1c03b007a466c30f914f00d1162e01d803d000e162c2d4827b00d20d2431d8aa124fa21ac346876280d301a44754b498c0a11725a3c17d1d092d0e7318d2b047238823e3c41d0f8e52ca550c03b007a2a842c5860927a101a61ae80688bd70d141b985ea968312747824b3d86b201a22f5c21b0bd52ce6003906a96633fec7d48f9a965f15142cf94e28f9f010c3e74af3808642fa569cad31f524522445cf391e86222a569c5471115163630f858c958b18343874a7388764cb2034ca7300d123ee309861b11f5107e3728007054a107a539c007054a4eaa536c04d00961ad4354830c8a93232c2a488d693530c8c0ac496d87fe25b24b9d3a323f64e9a483c5410241015e0d0890700ae30140c38c10927f32440648bdc8e9300241d989908aff11f42e84057920e068402b817f031a312a02bc9070342015c0b6817b1895015e4b98907006e068402b80c300120ecc35886b30ada15cc086893f0afe2f945e980ef019603246238c39081a46d42518749186a2a2461b811123f633622bfc90700ae061c2bf8bfa92e7241c53689a9030e2f744838a6d1352061c065897319f926a60d08bd3019626a2536c90701861ac4359893f21ca04324d4c973188d24fe01b85730ae224fa483c9a912e6241a529c4d1240525ce35386b112e6140a483c907019e03440d080c30d661a846238c8b1ebe068c0a38ad29353241c4d480d10342311c527c14f0186068a4d4c0c30bda103448380cf018a06840618bd3187226a424084b70cf231424d4c6c10d4e1ac4283497388024b02483c907175e2eb402b857e920f06845d98183179523fe98888708e930134539902d16a11b0623f85d18ade15c49a344a3881e293a05fc1e903f607f40fb80bf190112162b6856f0909117e33984b68797033496c919d260901061f68f8880270fc47c4400980264e84009915f0ade15cc00481e90082342c0f881e118f10b362b6857318d246d46014041801229b40f880130ba21d2402082cd0ab631da166c00903d23f6205fc5ff0ada17c42b98a5318a90026009856d253e00241878973135202fc5e48041002617443a48cfb01aa241c53e88ff086e4ac41668c2b09464c12166c0130ba21d2448380bf12e62f24004830f135229f447f8437008233ec06a856d0ae601dc0bb8c070eca1dcc051822d0396317c11c817d25cd02fe02081a10082002400985d10e92241c05f8a7d14da04ec2b68571059a00c43b287730796004c2e88749017e01042ad813b007a1a9c358843708ae2f1c22f932d17b6012436042cd8082156c00480130ba21d2448380bf14fa04ec187856d0ae24b741e582cd13522f1c21b8a95a6621d924d4c031006600bc4d48bac94fb25c44fa8c0e94db010400985d10e9233fa4b9c0130ba215b42b892dc887f03c496640098026174400480410e9215b42b883cb08ae2f8a166cbf702ee30a2004c041059a004c2e88749120e15b467f843f25aa25cc6528009253e33ca004c1fd008203340178013008e00643ba802f0eca1e242b68571079610dc04e8009022125ce02080130ba21d2467f80cd005e1a9c166803d0d62156c65181fd08be02fc67880190eea2b149588bdb00ca1b0653e8502817f02fc009445f8082004c2e88749019a1f8c22f807f005e15b42b880190eea1b0221fc041019a00bc16680130ba21d242b6857107964a7c21b81770fc601fc04e8775087e0064679855b19e110fe4b981fd087d29ae108900493532ed41618bba92e707f40fb8ca3058631722e8c013173217424b8c047008a31d2491c01f017523fe49180128ba34ae402042cd8276028609c8ca4813f19e43a8404192e60104009856d0ae22f4c9868b99189e26a461a81f70066012401e856f0ae6311c1fd82cd274231240508c3914d6035c04f87ad26fa301407d8fc1010a2d142e8820325f117468db8c36813f174460b8775189615b42b892dd07962ecc21b807f013d0286623856d0ae202840688bb325ba312a050c9a9186a16e461b82cd274231242e88c4f188e0fec0fb8033009200f42b9857101422ecc042802b01da03ec602813121d20b6416f8c3b02924fea050cc37008a305c6278c4707f630d40fb80330ada15c403f80a10eca1dcc360d31b0795028660b807f186e4e84624813d1876248c21b82c1014208e461f42cd989e311c1fd8be525ea2ecc06882cd0d8204d409b8c3b12e23122360c9a9186a16e461b8045189e07dc019856d0ae21d943b98769182e1b04982476981ba4392166cc4725ea2ecc0688be5189e0fec4d48c3503ee00cc024803d0bee17fc2f882cd0cfe2d1412d88ff0ed229f4602812b0ada15c43608f1a8ed323fc5d98be5182e4bb43ba8769026e4e846244a6b9876313c3748a6a9353313c4d48c3b03fa2e6462383fb0ada15cc2b893a1189204f43748a6b236a2c5c5d9822d07964a7c0688437188a011c78d4a6b8bee17c4166867f147526a66278b99188e15b42b9857104120b0c0e58be52742312409b89a925ba00c411683fb176603449098b271fb230da4d4c5fd221e248a2ccc2111efd0c162fb856d0be2) (ReplayFast.packedGroup 6 0x46122e4d4a1106513f64b691ff09be13f228dc419250a42c20dbc5410a86172436f866d0c9e1cf4815929706c228144ed88c9118e29c45058345036e176c28d8a07000e0a940ed89ff1412143435f91831132224c41088491ea6135c26a8589021e0ecc34990610dde16a4187905b0b0a0b4416981dd0ea929c636f851917c228240d789fe940b1504047c56f011d19b62a085c90dbe150c50286531f3a483494b836113c6086c3368745146a28dc1a281b70d761c3428d889b1132224c44f87bd104221247a98761054a16243498a7106b226e413d861b108608ec1ca855703660c3c169810f09ae284a538c2a51426143451cc4d70dde043c18782d08cdb1b7c7ce8519146a06bc50945db86ca0d142ed45c98b92151451c452f8a1a14ba331c1ff28d117262e485450a862832314c74f28a906de1a29459203e06dc44f868b0e19021e7b5807d010d17262a0854500ce023a044c0890165076e0ed85c923ad158620784b8811f1b8c328947314e20f948c381dd040a00b43578bf9085e4444248840f01be023c44886630c5219b2016d18714e208140ee83e50dc61944a398b6509fa1584092814517b200b4248434d869a4efc11182a722f218ac0e494108de31af493486f08bb7176c10d86f70c1a18ec141870f1136224c44f8f8b10ba218c7a98761268a09cc81e887328b20e641ca80cb08ce07c48a64c658df648c262fce2d1c52164470d4897868a0d9c7d788a51e7a1d6c386868d112d316e8db89f18f5e1e34005402d805a27c238dc02d0e352c460168b108d7300b435c476d805a1db24aec02d12b90cfe016833e988f00b48014b65805a2d923b7c02d0edd3116016916a988700b47e74c37805a507a618c02d24fd30a60169480984f00b4a484c25805a523a54ec02d153930760168c8e899700b42654c1b805a4f1260cc02d20810f0e01683c2982700b49b34c0f805a40b20afc02d02bd30360168c6e981700b49194c05805a459a5ffc02d23812fe601690908e6700b43994bf7805a424a5f9c02d21112fa60169094812f00b404b4bdd805a3f1a5edc02d2089219e016886697b300b47f34bd3805a3f325e4c02d1f81221e0168886978700b47b94bbb805a3dd2015c02d005501e60168078976f00b43129232975f34bc11a8e249747025421a4b9d8e024fda5ccc64f03c12e1e0d4824b236a459430f938896fb00b4206902081e719240794041808e0102526c2a714992dde0a38fb481f300cc07c4275804a09d2550c545235127ce36189f291b31b0c46c46038c062a8254ac60b15290aae02382aa8deb152c37a4b758d8644ba5b6c0071ecd002e095800a85e70fac179427f800e09fa4d3c349134d2da626394ba85630ac4a4c490f800e243a5afc00722712d5e003912096ab001c91a4b3d800e4922167c007059d0b5600382d485a3001c16848178a9a205a34fc69f0d421a8c34e82b88f371b443cd4b39869e4f72594c61f29192a862fa90ee952b18d480549898c9a4d4a07bc6fb01ed26060038f6492e71bdca3b49358c3e493a492d46328b523ce35e93b88c670dac9e546018bfa1802316c03525c104465948008813b001c9314039805a10441079044801703bc088400388764dcc3ba809d0006002c01c45d787524c322a4c4f1241d010606a8040891710ec19540b9825603bc05c92d080d723cc024804f00d60f1c24485411e76122c47388d7118a018403286cf0bae23bc21388cf0a2e1c8c28686bf0a9234ec86745d79f62403c39388dd0c6616963709472891701ac02780490846122c32888cd1e7623cc244854111c21694454900f11b9169602f804f009a018c42e88d711ba233c25e900f114a3f4c28f85dd05320a0c4398e6d0b2238ca2a4c05f002e0d7c059442780c2013c02580650d3a1a8ca5c43c78bde17cc245406b91e6249400e80651196236c03588c5078e125446783b91dcd01ae49288db119618b4477842711c201ac46e804f009a018c03285d70b49109e4928549084e00740328623236524ce34e86a30a0518b62a4801d00ca109c31691b2924b15b42a489251186107c45f892f83a6239a492c5490a6b131429a491d83a6230a485c13b02721bba2a4c553123a152448588ca923b154c4c0895f0a86242e02780491249240e0d3897285a7001c16948fb8102031c3c3877d0f3e47342a1815a91eb050c2789211024e13e491248eb8a8e150c51348c1805a41c2155c3f105551e0e0178a9481731e0c3fa80b900160f4a458c39f07d60efa442c02f01a21d9a3b1c3f3006a035409c87648b17052c7cb4525881a2212195c0cd26090b9e1fa83ba855700cc8d34281800e0aac16a427f86a23d320dbc7df203e20d444f852500d31774387403d805a012c827403b8d86432c9f04039806a10ec1f990f4806f17bc2fd825e805b00b459c858b167a23d2016cb3d0b16240c01b858b116200b201bc069007600f4304919b11f500b603486bb06ca0d1410d858b007200dc016803b24120cac44c8893113e1d8c4248f530ec20a0413f8327053a1a4c15082a305ce0c3c1cb86ed0dde0ff409d8f890ece1d943c687b10ee604440db92ef1a3d162e59c858b06ca23022c5c58b04f601a41a48b3911d624bc5af830f05ce0a944858313126923ae2c5821504f601a41a4861b0ec6482483c89888ec7224c44f8f530ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fa7ecc64d092133de00483f707d633da5a5cb4b2186178c452872c9faf012402784889fab12f484d4f179df23c5c724448d97b21232147c28d051e01e27e8ca210a86281a2eec6c32475167e38785dd0e190ba6224868080d30ba41b3854518de167c452851f0eb601a27e7c62324393f367a98fc986ca16227e3c4bd214252ca43ecfd50e1a224c7f88f2310f93f1658d883a9f8709ec5314fc1914a31ba7dcc613136d3ede2a28a209f5f27dc24a8a069abf173c97d90130a2d1366306934b158909a626c853e84cb357c13282691a993ea61f688fe9f4b0e7c1f583d69aef21c408f80f51aed3e3e3fe83d69f1b0d647be45af8a8616ba3e4c7c914813e0607a92c49c37108c9134a0193be150c4ed48eb828a133a0f3c8eb14022832001c0d1000507960f281e68c7f1bec31f4d7583d647e213ac34f04e930962158e1a973304cc6ba41b983d606e220bc64d082d1ae640b86b896d307fc5cc4a9d88562da2399c34f15390cce1998732926307244984025804a30923b5c0310ed51e0e066878289370da424d4c1d8c6230727bac36906ca270a7b9c14b26293d9e38786c323a93d9620482609ec3122483685fd0bee1232590c60503622f6258ecb1d1641380e75b8ea1071e380a68dc0c7019a346a0f3d09d03ce0aa41674f5d81d24a027a6cfb90cb92c868318b209e9303842f64f2b9e5639122f2c60d269617927a1c44d033500ee20c803a9e8341948de4f3b98260b5279cc0c7019a3472795c2df1b5d2c663c58b189dff1a8435986b117d13a6e73c8e4704ce359a170c2e105be3a6a75ec38f1d4d377e6ef8efe9d3319543a84e97885a108c29f4b498bea2d22727c5290a7d11662f885fd08b138e62f885fd08c115e635986b10af137c660982d09b470aa41694d9d9c9e24941c58e98973306a45cc4bf580122fd45f581390c5934966f88c3b1a4a2f92649c20f1a1532162f885ff04bd094612182510c0d31562f885ff04b917ce2f98fc8977317bca1b4b1d8b6e16c458e41698aca159c5c64015802a4bf40b44b8b80420782129c25326512d462ac8ec0968b497ca028b8a887f04cc21f4b35a6a22d441bc4a89886a008ca0d4a2d95122d144db4a298012095c5dc8c85192633c462a42dd966a28b42d88a2885b70b6c74b8da705be390216dc2dd1b460b6c6ce42dd85ba0b8471c4b358b6e2cd22bcc10d179106f61298245037a2f6430343c187ee15e41e08ebc9e3b08cc4db4f13809a080403c4d3f8196035469f4e7d81b62d4a1e0c3c10ee933e62ac855b1cf933ae6758cf887831fbc1e04f0f81a203146b34f0980624b7a155c65505553c1603e92d6960f03545834c979932325c35b408d9a7202346b3434b8696026c03e8d609a1701246854f039b7634ac2458e6a81674bf4059476383fa1d8a77fcdd51cc60e3c72a4ef7840e08340804eed893a12644f64ee79d06156473940d98092036403c4b07818e359a155cb0b0b6e2c1a08ac11505561e326efc277211a0e441c68dde98371c04327809318353a3e0998e8e8bab175443080789db7013c1ff80789d9b3c0c2ad8f0e9d6701347594ebd846a028a677c23519dd3ace609802b03520b52747c137025636626bac12d027635d2009c047002539b607284b88f97188c3e54c7787e60e7c63b4e538e6e1d2a725c5f10bfa117271dc46b259e1e141794e359bba37441c68dea857b001c15e86b68b07160c1e64e338496504a717ce331c5e07ec0f68e3a9c5f38cc71781f11ca538ce0f781fd03f238d2716c1fd29050f669d2912d07b1309e1568c2692f312f44bc4e29897a31d2585ca3b093a126458540b988e602e2692c13525992ebe6a8846b1cdd000e1f9800296872d0c6928bae9c37194c2a88abc9c331bf410d863b27aa40f22f0c5e122c51a2e30d82150dee10743238e1910c620cc44d90a30d16442270cc6950d124a0a6fbc407097123060a680e9118136b68ab8fea9adf1bec24e84190cba21ac7e994e91e4d35ae3a2835a803307f40188135003134ee07284072611117e207845e85af20143bd424d83520b5c026840b0b023df41268bd325c534b607792c48a5f1afc2974d1fa13a08146454a6f892a29ba685c0dd00f133fe025804d0605157e41d855e99f70134102807899f33c4c7844cf1847233be2bc89b699db08d46964ceb8ab2155c77f4ce983fa4c4a500c5470a8a2802673c57907ee471a2eec5dd0d16147a672c4c517390e6e35d839a99c7001c1a8900099c3054c13e45978c82165a426c1b3061e0b3a407ce8f21511986307849d0cc1110625e8419077243b49288cdd109a1554407844099bb0ee485a90ec84fb184437d82150c7609f432e886b1fa6537c793496386d61b5c1a2829f0c6718cc9c7889312c5335603a913a99733df46508f5c996b082c10882d2994b0c3c1694ca3a8e62652650c5c50b09327e1d483c8993b01fc0ac4c8f841a082412b4c8b97c20b3c15481de991300bc0678f889903036c64f4c798d9e1514393488b8a8e222a37ac53b225100b62628f370a9600b437a490b81aa1bbc375890b207117862f185e128bd31de983843b1c310cfe0b2833e98eb19b42a290fe98e71b543678a3498e319b42a2923e98df1514336872b0e5a20d48ca4be1854a0b3a5b2c0310266034c3ac4a71840e0b3a39ec40108fe4d82336c5451156) (ReplayFast.packedGroup 6 0x1fc72e4cc9a5aa2f92658c5f70be232c4660c67d18f932c60c48b738ade15b45b985cc94f70b0c642811714f6025a655c2c3157131f600483b31322240c8cf4c6b8d660b442ff85f104ba319c65e8bb098cf1acc2b685730af60b52631c20d0d4e1ac435986ad0d4247148d88be8920715b42b7878f1205316615f8b248b9f32f4168430580ea0c142e74b5ba06a0a4c0388304920715b42b78b5a846733146488ca718f631845fd8c2d0466240a5e6cbcd199130ee6628ca7071a32424c0c6b30ada15cc8da8980979b00242b68d15179a33c46314c359c9614fa55fc5ff0ada17c412d8abf136d30ce61981fd03e231aa619ccab03de31f243dc87b188230ec1c08c3e985f0b0c0c68bfd990a2fbe004856d19a234645e88cf118cd2fae2ff85f104b200241d9856d198a32446888c6115523c720afc5730ae214fc0af81928eab15b42b98754887f00241d980f1087e34925e7c13302722faa592c5ff0be2096c00483b30ada2c925e2cc51180210fc6194bad994e0e3c6624a2994522eb41c88bb4977f083433c8294976b3214004856d18692eb6004856d177e31646778ccc878305ec2b68a2903422eb41e085fd0ae615c429f8e4f02be3f64032805f09652eb60bd856d145206845d683c1886e0e441e04bad8ae615c429f900b02bd0f060048cc117de2efc62c8ccd09a20f0253ecbf1072232c2127c00917fa3424617901117990456004803514fa301c3b28773022a028c3c1824e822b00241d98bb513462eb45e28115179d40be0d08c39019e2eca808c4d107953406727817b1c95313e00483b30bfa17c46274be397c62eca679cff30a7d32f600483b30be215cc1049164980f33cc00440a1a0220284624400f980e003a55dc00907662aea62ecd0f19fa15646254c4f8e2e09a25e3cbc71a0231746788cbc986b30d461f8bb319e2313a808c13d027630ea805c06500be12e27c1c1c1048231127bcc24b24cd3bf6310926a9973001c0268cb918260b3a75bcf8317c20c0c3719188964b2a2c59289b69c1b17dc2f8867d133a1a026d1c36d1d6e14341b28af0891f42746d181de88c7192c70641cf88c6073c2474eeb850651c2774c4f909e22d5a772c7010c960ba631182e90c0d14b6381852c890312048564e8fa0220c1a732c47b1b5d38ee0108017003e08946224e278802389a170ce4305c236aa713c4532549383634191f50d0133ce1f583f519e537fe9ad85529be7192c32685529bd71b9418443e79ef20f9a6f3c6cf24a61bba6c6cde7026604ec6c64de79c1a04dc6c04de383e2004a5ccc6d317312cde2a38545166d34c673c8e6f1aa239ac71d8dba846b389c73282351a612e0e2fa9066969b2e0c2a18b4c8b37166c5d44de18f2e4e926e6c6b50a052e663688acc84ab379c8198dea82632e640984247848e09543034bff850628ea351c4ff009e2ffa280c69d0d461402274c4e920d936e606f8de09ae715546e641319d1e402c0988d729b2f36e46cb8efd07ee3b926dcc3f91b712ace5598ae69bc311fc8174db987e60fec7754d9787ea0ff47744d478ab6351a6bdcd7b1b2e37cc4388dff0f2a1e242314d479b72351c6f08e3b1bc540b6002902c8ba31744725503784422fe2819c5570aaa3792817c401096d40b6111862f177217cc3034eb786ca2c0a2afcb1b0abd37ae75b855b1bd540a632f89e296631b3c35d8b309fb301240278fd898cb159c3208c64a04b054c28d502186d219048ac501d84f6085411d501b8b3a083ca1c50199b0630325c8c2a505a52d165a28b90a02f1aec3754b338d861aec57645938b52164a559cb4d1666046c5595013851213621d5c3ab174540469f4830ca01b192437185c726ea100499b4e91a0f21c2c30d89b683c30784152830c9ca31aec93c91a4889311246d74e359ca238d272fc6c51ea920fe41f94ea9ca3394474883931cbd402e5cc8e8f1af92b1679c80c51a911bce56286f29c9700241d98e4aa013285450b89dd136650b44e4500398aa0af412b4ffb84120c0a7d7c6b3162e0b52776c6791bed383e7768fae9c0f0b0c12b4ceb9c1e33ac7034e0f99d6383a548c34325d906ae0d58a90821b48841988229021a00aa766c0e91ebd3a0e15282d09ca30e441c78e508617005c00d80b104560c2a2b0c0eb0cee158273dc5f50bf619fa703ce170aaa381a72ec0f1266a46ba403c8071cc60e147344e238cf21d32691cec507223a22128c0e304a20222676cd231c4633b472e4dcf9d0639ec2ab8dce9c3f01c48714e13800e491a694cecd1c25348e6918d290472387a691c2370466348a7dcc40708020ec2780c61b1f712e161018b849daf3b5c767855b1bdd3bee35d91689c231b3c91786ec95df1af4376488b8a1a222a53cc9dd13c20ee44ec487994f20d0c5774325864a21e2704cebb1bd2156c75a4e019c023c042ab85591df538067048e110aaa38027f4c4af095a01e27f3c07523e53d863338f6099cf07dc6734f0d844200aa780cf010ab63c32788ce151e22155c78a4f618cde03940444b7f81be2dfa6d7c6671b5d3b7652189eb13ae046c50d4ddb8c4a3fa26dbc5591db9336600483b318ce31fc5458cd89b3b0c2c3404905920a3d82492c9251b3a376a182c5f70be20c1433d45e18a8a12f42f04daf8cde181a6cfcdaf1b6e16446cf4ee79dce373a7eec411081a)) (q (ReplayFast.packedGroup 6 0x318416182c91759028605080011a21028600080a1090a344a050c0012575027e2b7856d163a2c7c2228b22812f15b42b792c8801f15bc2b685cd000200246828d1117f6134448140059a260006000806100ca145c4cd80018ada17c42b786a10002003c04b818d031e060c04f80050e3a2c5c5ea8bb5050e00145e680090ada15645e3409f8002003c0c18097014216f404f824e8143003c0c6815e812f003c0c1800f012e06341244097812e003c00085f10d423dcc0c7871d090a313204bc00f0306028400780970493063c65585ff0be209742b68a288143025c0af84850141057e35986a10d620004353800f02ee1b2461a40a1812e17fc2f8800f031e09742b9856d0af615bc2e686b31c1a0b3a04bc18d001f025c007818923be2b3c9744097812e17fc35985f1014209740af816f05a9057e04b85ff0be2028412e8c668143061c00740978312003e0078249060a000400780a10492025c04f8e4b02bd025e04b825b012e002401a8c51180234645e881a102660fdc5fe8b17045a484c3ca8b271a5a31fc4fa8c1484b72b3c5fe42498bfa00043589349001e092412d80970ade15cc7ff8269050e313a134c009006a314468c8c7f19b206845e783f70f562c9a12dc359001e092400080a1012e05f463185b918060d7435385f70e8600243a58b5b18a2346463f811503420fdc02287491789093e68b8c510aae3432050c00f032209a204bcba709463132007c5ff0ada17c404b800f014209740b78a288143003c04b80010d4e1ac42ff86b30d4205ec36480a1070605ba050cbb1001f0f042b680971f1a31a43aa825b032240bc0be85fd00021ac49a4800f0e2e1d4429f914b086e3f3c05085d119ee25c41278c1717ca312455d876a849f00241d9824f087e268c2ab8783185510fe7848bf487832b5c12dc001001e1c5c353874b0e820d3c12d82f106f1096e35380010d6217c42fb8097001e1c5c3a8867f02fa06443568eff0d82141a04bc09704b615cc2b685ff0be209742bd8bb084b7025c00086a70d6217fc359856d0ae61a840bd86c904b615ec1c1c00519e5096e5d88097801e121400085fd0d624d24627400f800217dc2f8800f012e096c33e8bb102de31540728453250231f212dc6a10d4e1ac4359899d192e33441c68cac812f025c0c88c5922b5025e000800f0d6632d452f400f9a2e340c2ac8c50800300040078097030606240c3828723be2b3c64284a317dd025e04b8001001e0a1c12d818f150d0a1e33c809f000a14f480a425b80022cac04bc001001e128c04b825b013e30bc143425b8be21a8412d42878002003c08a80970e36083400483b3013e0a1c0c9815f0a5231f47f48e8d063a0de46ff42878002025c134c6b30ada15cc8da82d4812f003c000818f06ba16e408a8249094615fc00483b30ada15bc04f8a8b13220a1c5ac400f801e06240c381830002477c5678c852525003e0008269000a2c5c359800f059e09a40028001041a0e0c0c68177022e46c404b4383801e09a40008305800a3eba134c383001e1c6c0008269060a394c43d43838002003c1c1818d02ee29ea1c1c56d0ae62ec48da8d0103250c162fb856d0be215bc2b9867b19a234645a292ad068a138c7ff828713c5003e00085f70be2003c0028717060a4ab498a867b1abd003e000800f031e092456b42698ada15bc5d38bd52559003e0be81910002063c35386b3041a16e41ac8c63001e0bfc273830c801f00241d985fd0be205f40c8818f001e09a428c8be3199233343f18c1684b700145df871c822b03ac2068c0e8003000408a818d031e060c12d8ab9000a0e0a12dc001031e1c6c08a85f10d421c740c180050ada15bc2e684851dfa2ae42b9856d0af600241d9856f0d4248141be8a8d1b4632341c58c48822b00040c181151572000408a818d04b617fc2f8825d070715b41618a2884b717fc2f8818d04ba1acc2b685730af6096c4ce82ce84b717c42b6856f0b9a17dc3408e530782310461c8383187d04560c78001822a001400086b30ada15cc12d914b03960b5212dc35d022b000435386b10d661ab4350811502e2061c273921717d105be35985ce822b045455c816f022a00045d88cbd18aa029c0bd84e70af105be08a80010ada15bc20892db15710456000816f022a000412d8ad7000217dc2f881510ea23f7428b425b83222c940b7d14b0ea9045626d80018bfe1acc2f88001022a05bc0c3825d095a0b44359825b087d12b62ff85f104ba1acc16885f70be21d446338ecd0cfd05be0008ab902de000412d86b3000a10fe65e82d487832fc453e8c8684b70014633416f80022ae40b780010bfe17c412d817b1a02097465e83c11769096e0b78001022a064c2fb85f11ca61d2c3a8867f08a649d429f416f822a00042ff8e530e96319c6358ff302f61c4429f41158bee17c466085f10bee15b42b785cd0d02297c037807303462dca000ccb119e2308c2bf8c0703220624817800f02fa1c5c00480350ada394c3a88cef0a7e10dc25684af022a2b5c7c68e2f12e201743b287e50ee62f040b78c49176600045f2416f980e00240b78e4d0fa2134421f4115a05e003c00483b30bfe15b42f882bf04b628b408a81e918d201e418e84be98471c5c2fb85f10cfe1d425e0cbc1260a308a678ccb10e2e12146278cef8bee394c93a874a999b) (ReplayFast.packedGroup 6 0xb7c6a1483f887e411a40dc47d268d1b2610086c88fc7371c20784010cbd16ce1e885b3237d161e16185868f7f186c86487bf04751f6602590828fa3192c94b435586ca3d047e4433386aa18bc1118007054e45d49df835b08aa0ccc0e088a08677436c797833a8f9f4f040d48d211d650b4e0c782d28ef70d1483b89f3106e177c80f8f9e892f183c24b476b9eb246344db475586ae1d3c7ac474986ba3e82399c1531c51157e25e85450abd0e6e1a2821b1f3e407c44f839a81831a3c7ed4091a22e0244060471d913e1d8444d87bd047621341ca471b8d9e3d148cc47118aca16dc42f46e3868a42bc28f46a185521a82364d09d191509961328e688d8f501c71a444f844a3c32223c44f088e0b320abc157141d1b064a38d8e8d6f088c1a990db02f6508a359c007278d0b9e31282e68d63174c33d46ad97b22af4015407b93ba01ec4e446a782ee5212350c1c1059d1a161ac925c8ce30d3c5af465b869e001c1538459180a12ec812462d850651ba048c091059916c62d485b129ad181e1418fc28bff2bf41898a9e8bfb27644e2811b13f117de36386e3126900364f48a41001a28622f8cb970a5b2bfc03d8ac88003000429645d180023ba22e7c0011c7516e60008e6485d30004174459380023b922c6c0011f051126000844889d3000427442478002091a128c00104a10c2e000830a85f3000417c42bd80020af22bfc0011b5d15e60008dda8ae70004709457180023d822b7c0011b39094e0008252837b00040de456d8002306a2a4c00119c90936000824c8113000404445078002152227dc00111e913960008b9c883f000420f44db8002257225fc00112e912b6000915489470004622449f80023eca24ac00128cd0096000802481270004049448d80024d42243c0011ee11216000935e88c300044c4445980022d5a084c00102110b1600082c485d7000417542b980020ae2222c0010ce1110600084fa887f000491243e78002462a04ec00101390f660008b3c878300048d6433380020cca1d1c001112103fe00080fe870700047b7430580021392173c0011eed0b3600086068593000435b415782ae288a143c3cf0b2509a600381c30b19096e1cf83d6849f4a7456642499102242a120c5f50bf619ea0f1c653091906ae4b18b6a830b372486c4181936a44d450e416f86ce277a0b6c5b705c90446037901a819f20fc24440bf8cee406205ec099158902a60758eec810f031404340a1868a1f62034c34500d1001631d8004813f1b3c5cc4097848206aa04ad03116690216003873280cf183c6b740578d8a1102007c095151100261f783d8800b0d947c840038d8a3372000c00100ca018428b899b0003000c0008b11000a015c0a785f70be2145c7da8fdc800b000426d8d1100ae00241d985fd0be200140bf846117963d7404f843b19f900160008d1100ae053c00483b30bee17f42b68bfb25f6452c28b89030eda103467a845919fa027c088849d093e12540f18b7914762cec09a8979090e1544033400380ae000400483b30006116471c817f02da061405e808480070004588805700063444002818102fe2ddc00080a9058630ea002c0011622000c68880091a0a0fd45fd800f09a2025c0508bcb087633f40028679192202fc06787cf182208cc02b40a18002003c02b85f70be205b40c280a10cfe2fac0b780a70af208ce0a09236800700046828057001217fc2b685f10ade1a842e68655000606040b5817f0e4633146168bcb00fe092467e843b01a24c1c3ba877b1a261fbc40d8bd50466324412e850d046e2992124c0010946267461d40038b52000468280090ada17c42b78bfb09a204dc1248bcb000a12145ea8cfd192210ec0018b0f03e6112c1728b148493015c0c280050ade15b45ea800118762e047af8056846700241fa856d161e2c4c5868b1505ce12942aa86bd0c260e8c94140bd8002128c4ce8a5f0cb6082c11940858002344400483b31c72116421b8d0500ae17f42f8856f0ae22fec00784d1026e1f2c1f38cf5000a19e4124893f010a02f2050c98100af000462580a10d0a013c67b804b00ae013401f8001001200d46088c7b19ea344409681f1073e16440afcf8f0eb102a6000800907662aa455f40a18002312c0d080a100120ecc97d914b10fe02a403c876d081a33d467e8c5d008e0e7c2738c11025a078c22c815e83c7011c00480011a220fdc01a83b3092a10ec1798bcb0ffa1d640fd81f7059a32445c38c6082bf00240008d1107ee312c0d083b30bee15b42f88573013e19fc0f1916526fe057c1168bcb058616e46198f1a83c700241fb8001006a0ecc5548c61077a07dc879415f800215b43aa937f033502a6004800110fe34441fb80350ade15cc094814b02a205145fd8ca7182203bc0fe8af305b20b7c0f18c7a814300241d9800102be10dc05092bb1a26312c68281a10276155c687857f19ea09242688bfb0152045c5e4424980020024481862d0cf207ec648415f800202842f8815f089600042b68c4b1a0a155c00482490a1a0ee45ca913116222dea124c0090002028495d8c4b1a0a155c687857f19ea0e7c023813b0342344c1fb8035120619e464881fb00ba20143f283bf105216b41eb415f800215bc2b692bb189634142ab8d0f0afe33d4023813b0342002401a8097163a13442868bfb19ce))) (q (q (ReplayFast.packedGroup 6 0x1e343fb87770f1200c409680bd1aaa013c6b1804d1a9a00740298de31ae201046a5811f0eca482c6b0810b0aea0224458410b809a35340f680130036018c0e591b5045a3474085808c823f013c6b1801d07d6047a020c04b1a86028c6a0800b0f1a1ebc018812d009e358c0268d4d00c2018c02981eb034e228c0dd80411f1234742ba8d6707d64dbc6b040a38096350c09680bd1aaa013c6b1804d1a9a007403282c31a9605f40ba8d1d0472228c07c87ad07d61dd46b09319014505f679c8175831a35b205ec04d0096350c42680bd128e350205ec17d1a3a00bc0278d6300c2062c6a480bd02ea0fc41f78d71262a35a20bac04d009635346a1812f01b203d41c78d4502ea35620c5c1831ad905f60bf818b02fa35220c4c38d002505f61c78d58823f482c6b0411d8532004a085c1e903da004c0758677053103660f782df15e5022626884511ad1004e0448d8500263754085878a8113004c2e78dd4803333fc45f4013823e39e42ac8e851d1205f40448e8108a23a2c23a8da1003236ec0bb8d85023a036469580cd005e094c27188711cde1e6400982f7100d05f6742819d1bbe00640be8dba823f0224740819d023a2e3c6ef411d80322d1c6dd40d99d0a15e400cc15301123a04129801901b2054423a8da101ea145c7cb92d3081a39ac73784f9023e39e41cf91ed0f3211943fa930081b300647428191073900660448e81193234ac00c814b0702368406c8e550a2e022474083e9081a104473c8ce91d15036664c80891d0200641c08da101ea34ac7428253031e0364731807707d2103420883111cf23a2c08e931303ee07c416c8e21248638da00cc43f1a56054c0448e8104a6361407884751b42006406c83e9081a39e478193130eea1e5c0c4811c81b302248708e8080333614078843f1a5601fc74283cb01b2054c0448e81033a326472a8019032611b478193051cf210dc58c87810f46056c28c85af0a7e4bec8e68719250212cc6a8864d074500661e5815301123a042068411080639e47458e6f1e0600643ba447581123a040a2851709ce10346c5443f81123a0421f8da108df05147cb443f81123a0420492eb087d11b658c877481b303641e5c0cd018e34ac97a8d508703052c3e680fb062b3e14270857286230c543ca40d981b2022474083111cf23a142ac8e8909ce368407a818d1a56063c73183810876162c7354381865627bc3b8853d0f3e28641a28c9c862302242de8e8081b3022474082531b0a00c407892d90f1a036474488fb0ab2354473c804901be1034856847f1cde4bd469583cb086e0e0434d8079028a368206cc0d91b0906260f482d906220bfc72a40d981123a0427385128113036423a8189033a156c73c846d0112064a236c0d91b7611d46c280f108de1424735894507ea209a06cc46d08ea36140c4821f01b2368223ac4750b9236ea23ace85031206740c68ddf1a5611d40c484d3058636845a180f525de37843ba446f831211b42378dbb0b2a201a237c46f1b0a17260bb8e848b2b11bc6c284d31b4203d42378d850312398c74293a5031a1e5469583158ee61e8418a44d381f64cca237c50d08de3264236869b09f6368223ac189100d11b60c4839d833a377a18ac0cd0b2906260c489351a5603341a0846f0a82142464a8d85062a14344a284d31d0a156c285817d1cf236ec2268481080e27e41e2930b079a35441ce8e6f0f52119423a84b1289228d4236853b06ae0d7c51189e7137a1724a59446d93f214fc52093f90c3211b45214315942e0c54289c69b1b410c5623785131d0a05f46dd92d9062a13dc0238e6e862b24d469580cd005e11bc1298c990f1a3e2418a8e5509f7001c27d493583223a123d4d22323991e2e10f8da085770aec164477f800e0b2234fc2df0b9704b48e744f9881a10242018d3088df155c744443f843e36121c0c04703d201bc03b80131f123a2c1f783eb07da3a047358e7909be172c25c40899a764aa432680888313063c742410b82161ea46dd410b828239f40c48b53246e39e41c085cf1b0a042c8e28e55026a030c6a891cd0f021e2c8d743819aa211bc5d784f71d11062673e8d51070239a40a08c99210e049c0d192371b7603b40618e7903123a2427c8007087d0626040846f239a3a143bf81890f4226a473143819cd20e0473181891d090e061c08e5505ea1a7a3d4c1711d091a7e1378e368b9f060c742443d86da2b0a21cc40f19f5026e9968f6b00fa10e421e8f5b013515e60bd8dba88a3054498a42f783ee07c47108e3705de4272129cc99027604e409681331d0239546d08d85048f1f3417b82ed0d3e138416440d9a816201a044c451080e4fcc2288407079a32640728451080e02242bc822104a6388423294c3045a15d4a2485cb175238dc0dc87a90efa091c80280d9009635446d08c5b1b0a05fc0b98dd51b76031c8e642479932039422884070112091c12985cf028e053408045cf9932094c7108247045a173c6c28c5b1b42050c6ef45cf9932091c0a48dde8113022430f938a869718942e7408d9e1e0234787834a9217154c78849038ab63a9247ac5590aae3a7a448cf0f1e352206325829890ff19ac14c42b5856a057486d4733800e30a460283610e6521ee310874528a9217e0718f788b2b2a4464e41d58c8207542ca468b82ae1a2c006484d9a9a) (ReplayFast.packedGroup 6 0x22944248fd30dd608bc28689431f622582117c94d12fe3c7c4b7412f8092013c1e39454813700642d0809a817b00642d040b78a2e3bd204dc019009201041b0804d0096018c03280bd1fde22a44528853016e092c473809b131a04bc2358db11c8e0b7c49084db0ba615e44cb412f809e01340258f2b10de248426d899681371d6c00c836100c6019404d812f0b4a174a097c6430df20124020804f009a168c4c185650c2608bc7798e4708e204ba117c0490082013c026846b08ce3914097c26b1e4d026e35d88530df200640248041009e013401f804b00c601942c785b3218e174c6cf812f0af222cc19b85911de6032c2338e2d0ece1dd43c087b1013608bc748409b80320124020804f1de6032c0268e450d06159c00d822d0372317c8da809b1a6908be027804d0036018c78081cb136e514c1178c5e8b2311ac2c88e46866f0cdc8df45798b5a21bc19bc46b1e15092e1b08fef114a1d6c45388490c86239c027804d0d9e092c35d8e110b52168c19b90dd11b50cde88d89828497013c026898d15de43742d485a3132d02de00c80b713420cdc2ca824a866f0134025830f062624841528dea816f006492b83611fde22943ad80b7132a1aec125830f0626269c48d90cd11f9092e32180490082017c0278e11049616a434182cb206902de473836100320124020805f00c602dc19b82910b52004c13386ca866f017c03182910d0502de1b08fef114e2124454943b016d092e751846b1d3902de00c85b30d761b542b388530c86012402086ed237e405c36590c7027a11ac116801900920104026803f016e09ac74d80f912e638ac448824b1a7102f61b0895912b61aec8cc86cf1152229c452885310921d6c88d895524ae255c05e86ed061e269c47b907b219a245205ed25712ae22943ad895b12b21aec027804d0b5242c478b89410a7201ae4a985c912b50066035870700321d2a04fc2ad20fd0066289809f0e021cdc39880bd0032239a05ec06100c60c7c53685728033232c026804b00320c4c16d83690b2d027e2a8851280d7239c4778513017a027c3a2806100ca145c03586ff084e047c2bc88be80d7017c027835707820cdc301806a8783013c02586ab1b99027e28980bd0e8a17541ab83610c421504030804d003600740318065000e512c22582a7078a14ec1e0831f0d660b440878177277e4ed48b2948b0b52027c2eb850d28ea1c6c3e2899f124e408448445d792ee259c6d689168783001c1b0805f009e154c1e08603097652140a985d712ee31d44b045d791ae018402f806300ca38a447845d58b6a02f6a25874f0bae1de4030805f00c601942ea8861003a0f1485e85df0a76068c05e45df835e233a08fc017003a29b408f45d780c2017c03180650e9e21842ea89932896252400e806512d20f1440890bd130d173e43494e68b4b19242d2406b80d614ec2a945c9a18625422cbc04f00923a542358d528b2b1aec35f896e8af3018402f806300ca24744784515809e012c28484fe8a27013c02584f980c2019428b84fe89db3f7c2a944db809e0134324938c823b195402f806305060472269c6391f25123e20e868d0d32150c37144778a86428a23ac6d90b2d11b65108a230b6e28720a8d187262a461c7ef8205011e05440a5848e887f0a4c9f6801287a71d1485543cb9cee39fc2aa8e86873b39fc2ab8e86871b0e34305860f15550e361c683cb035e2a8c557839d158d0f2e54d8aa7156e0e762b282b6871b2b040d78ab486ab15646b9432da85e44d2188d4b117490bde003852e85a7291c38640b585060d1430686fd0c76086c1b282d30e161a2434683551f9202d43ee885d10c640f420a8fbe85a7086c31d86fd1136224c7c5885d1ea64d1481e9487016a124ca14411182220a62160c00718260b2215ec049009e3f5c46f900a856f127420c8e1884db18c41668225206d094e5ff817c83ab1b64141907b03aa21442ef898484734e6c4228a94846f0b4c16741cf8c32190c37b85472162226c44987d71e4611dc7f7872704da1a3ca2341a78a7239620ccc36d18dd064644f859e83170a240bec293002505d6153835127e1047e372898f09b5042e0ca819901c2068a05ec5cd05ba34a2059c6ff0c42128a046c4ed107d00ee30c803a8113040c89b40538b02175c15e40418082356405e8d5500a60b046a040538096350c02982d9128d014e05e8d5500c2018c18f40418082352402981871ad9014e0208d49031634746a08089003a01941e48d410096350c005878d103201346a680b31a9602f46aa82b7025601046a48341009e358c03180530aea45e42c08d7103e216441f88c890b7e004c32a91028113012c6a1804d1a9a34740598d4b008235240278d6300be006c0318d6107d60e7c003800b01121e3411682370fee072c0098575077a0a6c21d8ca10b0a4dac6b34089809e358c6b083eb0096350c0958d1d017a002c3c3878d0f221ff43bb87f7105602340448d6909a2073c28a825b065a22c2044c04f1ac60e7c1f5804b1a8604ac0778089243e10dc972846507a502260278d6307d602f46aa804d1a9a02246b8859104b502ce11c8c5a81470e440094041809a35340258d4300c2017c0318065014635040208f3901a62c1c009811f1a96316c116810b0165047e00b8e330217114c6b640418096350c0518d410016)) (q (ReplayFast.packedGroup 6 0xafc12a809b13aa29044df8a19145e1b4c28686170de1026e1a482e5136d01ae1538007213a07641a791c880cb33e47384063802a018436e864b08b21f4401f82a7000e188c3808bf7098e1214166842900c603cca6d83c9002a3074a42834f0ce205cc0bb8cb908b619cca0b4063802a0a9c0038bf70ce2018c8a184ff00e201d420081a30d4e3802031c015054e001c5fb814b0b1652140bb8173099e116a030c6dd0c961d0c22c87d10f9a041c999867080bf33e473a404f91ea240c750404d80963b642ad8ed08097155c0d640419d9e36dc6f7403f869e0054153804126b6192c36e8007180a1c0460e941524aa0e0c8c7803f27f6169c68f865e80830054325918f054e001c31187010cfa1a0420784af24aa1b745fb84e5180a0e0c166856f0b26111c263809317ba17cc134804119720b3c2d38f7a80830054108913f0b32066a01fc0150e02192c3118335059a109404982a7231e307400a8623282a4fec16882cf01fa081c01582911fd2070c03886b0803b37441aa8dca8037192c16640198c6e3d3200bcfc50ab900560208017007e013c29e853b009624bc01f8041002e0054392801902ea24aa00cc03f0082005c027853d0a76012c1b58019125231c44964019802e0064027853d2016188400e8065078a010400a805f0036018c1ab9455054e4efc3598f6d22c9012e48b8913123201261b68c708083005c00c8049007e013436a863d0926010446b85450a2a012a020c0170032012401f804d0dfe124c2a0900f11561d7c027853d0aba142446788d7118a0104638404f8136005a026c53b0135012600c804911b9012e7a887268093017c027804d00ca4e3426d8651096d005e024803f002e0a94026804b1342107c6f5897f061e25e44b74049807e005c05c80490d9e24dc034841f12f9012600b82a500c201340258309061e012405c806b007e239c1a28531072e1aec44b84330bb21bbc2ab8efa80d700fc49b86bb08660282030c6e5002f005c024c36d007d005e00b80b90032017c031806100d60124335829a809300fc3928019009a012404f866706f6099204fc03f0e4a1d3404f801280d7006405e835900d63fca05ec05f00ca12cc326900a80d7017c031887e80c3005c05c803f0e4a0dec0358061121901ae05e86d7053e47a41a2806a817b248403485eb1232183430c891f090e244a00bc0b9007e1c9400c804d0092005c1ac836d06f601ac05e890d068a3ab471e8d571c46099c72b40bd807e02e4392837b06da0186030804d0096018c3a5831f05c101ae0358938802f02e400b801b045502e600a9485054e436c01f872500c6017ca69874b002609ec45c40b79a46385a04dc09b00310286796892a813f0a0c13d890081371a5ca25844b0cde402a035c9a103a62482020c04f009624cc1b0836b023e22fa00ac5130a82054c01f872500c2017c026806300ca010400a88d709da237480788a5052e3f4c477852306ae109c20c9119118901062a08153007e05944618367014223bc020901f115a46644734041a24e4ffc45c403f819e00fc020806b0e02006402f804900c6019425c84b7057a10dc23286530e6e0a6418588e111860a0c1b28d2723de353a035c01900d6026c3a2804d0096205c36e87d90782150439b8551061a232c34588b881370184267406b809e012c03583d914da1cdc27c406b803219cc165809b117e230c9d788da80831c0401f801900c2006c0318041054e0d3c035866f0cf2199c339831f0d6619c404f916504464efc0b99422813f0d3c030805f0346006400e8065263a0f142238c21032e0cd4492409b8e8a23ba035c05f0032019425b8551057900fe067805f0032019485584b3096e00fc29e8539092601840328517009e012c36e92550a06150425d88d7013601ac4a88959107a42a204dd0a31fe220ec04d403fa15600fc477801900be019425b864b096621840318b6721e2174c1488ff4807f0064249805f00ca42ac40b86dd096e3fe42a088d7007e20f404dc8cf2152239a01fd0c3119d006600c803f023a2382020c6df06ee027a01fc019013600fc9ad806100be018c032836d11e100fe00c809b26b602f437b80b701360064027804d009200fc4af88cd29d6253c20a8619134a1aec858804119be390c138889a807f02dc04d86550032013c00e804900ca010476a8ecb07da00fc6c4812f086e03dc1e28ec8807f026c00c8ed5009e3b2c1f680490082032c0268e43009636ac05e80b70caa00fc01880b90256002c77087870f1a1df44008de31f1247342528ee303da370c21b861900263b7c77d86650a52092a097c0cb094a204c40a877d0ee647349968dc302e634ca07bc43b1dbe063469940b7809e006404d8049008203dc13780b681ef3b542358eca81b30854632409b81361504289409b813602f605e88ee816f0124020804f009a39142358e468137026c067881700c60064032886108c604bc030804f009a01240258fb5119637f458388d711ba02dc7798db11c8e0f440cf88e70ace107445786bb0da203dc06c90d3119d02de024804100c2013c032846b0ab602da097c09b1fae1544067c06100be018c03288f08137006404d8361119a012402780cf0b5253ac216812f045d092e4be894b1f62403c39586cd194508be11789a112d625f4898894a845f46643678595114e) (q (ReplayFast.packedGroup 6 0x193c36d835f0c5e112ca2580010caa1bfc02780952872169c202930b226a4ecc9c394a8812b01ec04a82cf02021b2435a818d200502569bc8b8504b101ee1778be0809f18bca2a80010caa112c1af92bd0c9e1b6c2c793ff0666512c37f81c9038224c42b9807b05fa0bbc7418b55030604242ce80950fc64bec70f81e3009e09547078e03071e06dc2368e0482130d7c5aa862f0896063407fc4c7033501ee327943907424e32038ccd51c0101362908523083227ba025c0ff0212064a010d4b3209a134a007c60f093a40f44358fd3050618ec20c8067214e148c10c821d0982130c1b14001889e01ec000800f0cd20d6a007c35f1772029c31786ff2226041c22d4001889e01ec000812506be18bc37f800f22260c2c22d400f8002113c03d8071001e19e41ad400f824618bc37f867f0cf60a3c00784f108b5003e22a86e50dfe14f438982a508820b242708413059613f2000c35b00e201ec227835f0dfe1d14a25800100ee01bc1468c530966003c1be902d051a0ad40de93ba801f1d141468c530c5e01dca25806f09660d7c146802104b208847d583cd001e076c12f402183fe3fea007cc8f04ae07fc1814001889e01ec038874503ba0004003912902f60cec2da8745225205ec19d818d030e1bd4053944b00420b641af862f0dfe4bd4007804b0dca0c2433f885f04a23eac9fe8483009a04c46a38de4826304c46bd81951aee251c3cc8d791b0234fc7ab41959b2a364c6c8832314f101366be89471b31012e16c87450042512c37a800f09fe0ac41f083d108e1003e2a981e71c16366c6bf8a5309fe4c2c6fa400180421d141af800105be2ab419d82e702f61d1c280893309060742000c19d014e512c010874506be18bc37f85b50096013433f885f04a2090c00091290dea0634007842b06f5003e0ce8553070a0952000c69d0d4a1c4c1838e01058e24cc0ca84830002003a026c5b50cf20134122800706be44a40c682a505a9097e05386e5052e3a3a026c35f0c5e096402682af03521412026c35f015a0a944878061201a144a025c0a700421d1431786ff27fe01342a081e700961b9435184ff044211e4166404d833a029c01087450c5e1bfc0268ed91b52154c3728465061219fc76b84bf02f635744b28dc0809b067405380210e8a0b641af862f0dfe04ec2ad86e5009a154c23283090cfe12fc76b817b04be031c6ad430988fa16e42818221020d097e6d38dbf1e96356a026c04d1d5619e41c88e6683bb01ec372844f00e21d1403d81dd06120d7c22a87130a76512c010862f0dfe097c0c98109095a0ab4173902d11420f9c1d783c517450ae65138a0f08be288a12fc58702920b0c70380ff05720a3c12f867923fe0f441d684128613477c7668c5283bb1d141af862f06120df4181848903ba13b2244cdfb17cd0c263a2835f08aa1c4c31782ad06760b9c45086e503c30ab41f38309035203ca010c4a30a2e133c20480210a7a447a010c6ff0c5e128c28b8fdd229612fca6d92fb0eda133c3728745000e4ffc152845b060a131c264848907a20b342388ba3004252141be81e089470d7c4874071889e0d6c33a807b06be18bc37f911300e2116c092830b898e041c053830a80e319d4317844b054a1adc1af9113094a243c9ff80070e8a1bfc27684f90a2a01c437284ac80e30a9412584a503263d7c03884a30ba5145635b80ad00c2171c1be85138dca3a3a27cc18d1c0d13b61be8eb6852f2a7414b404f809e37646eb85551bb901eea2584ed0e4a51ec22a84ed0e4a13e403d8a1689f314ec27687251f7a055c2768c710bf913b62278d6b28f63b7226dc50d0a5a0ee44088f351599132e4088acc896f121c57f44a5863607145f044a383b6536c487845b051e018426484c7015a066a243c50d102206dc873447186be18bc37f844b08b613243e7810688cf0c3c231c6ff0ae63fb4741445f8d9e46648dc8f2c88b71b942b9444f889e4ffc510444f947628541ad85190a65111ea2589ee885b1d3c0094347868e085c3df41d39492074c53b4429a782041a213c823111214ba212d1ef103d0b061ad89b3031719540c54015802a0b02136c01504d9103e00a87328667005419940b3802a02ca1f6c0150cb50f4600a844e8793005435641e3802a078a08ac01502290f1e00a88c0878b00542c640bf802a02fa086c01502190f0e00a94be878300547f4428f802a0a3a1d1c01516410e5e00a8df086f7005479d41bd802a06f219fc015067d0d5600a8a6a866f00545be430b802a2eda01cc01500710b9600a859885c3005462342df802a1dba15fc01509450af600a94ce853700546214297802a30da148c015149509c600a8c3084d700546144265802a309a125c0151651021600a8084845f005460e422b802a132a0ecc015078506b600a8c0c83470054526419b802a302a097c0152009047e00a8c04823b00545154107802a2fe207bc01517ed03ce00a8bdc819f00545ed40bd802a219a05cc01517a5028600a888680f300547bf402b802a00aa030c01500f100fe01f8061013f1cdc035c73100c700541a78a4c80c3188c32587010fa21b740308063280e37241d1908102f2450c00a803f0fa2018c36e8459054e1c0400380f30992192c3118bf7059a2f4ca0383a321023d7c187874500d6169ca0b81b1278213a42d4845f0366) (ReplayFast.packedGroup 6 0x315c0f591fc8207014c0848c6d02062fb409a81eb02af0b0c62b410380aa32fc1fa805305e232bc0848c6d05b201442b5856709a2048c3fc87e50f6e1e440eb81ed04de320c5eb80dd21ca040a09cc3f50245014e0298e82826f15ac2b281ba80a7015465f8c9b05b215ac2b3810918da07bc0eb87b910b604946658bab026a32cc2058be100a6082c2c09200826b0b642b58567021231b40eb87b3008a015465f8051006a0fd43ac8cc30306063461e80cd177904962b385650dd207f41fe85c082130bd464d8055197e0b6402885670aca042466586e903fa0ff42e0885b0faa0c62091c5690aca13441df410985fa32bc17a8c9b026a049409181ad197604e42798cb70212032c068813682732eac22d4137977a4bd45eb410982120bd45d58137196609345f0413780aa32fc1f7804700a215a42b3803502bd042617a8c9b021207e46418055197e13c40918cc7035a155465d412b9976039c2ad8c3c80ab01540958c6d05ea326c2708108825701545d581ef03d6326c62b86e509c20b1202ac2d90ad6159c02a8c6d03ae1ee4402856909ce13ac6638cb7264e0f6c65d846508e642b45eb4055825630f417e8caf05ea326c02a8bed006201442b4856709d632dc023813719660fac1eb87fd149e1d6209bc409026604d61c38c8282670804067413189d632dc0238051011a0fc498f412b85fa32bc17a8389193504a606a80d31976320c100833682132eac0f78c6d05f60c043bf4103a40e307a046c5690ace13ac65b83f107ad01565d5838080a3014461e812d181204cc5f68139193604ec65f8bab048d014602a8bed0256302409b8cbf00a22eac003808c80a3014465f813700b101460288c0902560162080c07f01ff05fc5de40f982d6307a02ccbed00ab060c661405185b2015402880590ad615a42b380f917ae03fc076810301f6307c5f68081026a1d5c64d87b505ea075c63640ff82522eac18a40f982522eac06d8923062902f62d4888e812b0a9c207404d8df61f1a00cc351000e006477e8a1b141e013441a836d0cd9013650780190a8a001c1a88efd0dfe512c4f7804d29c6054c25d845b02e9006650a8001141e025400c84470832127405e85f50c4e521467089b6817b10dc50886dd010902ae38b80128033025400c8a0e813b0d8463a40198caa1d544db8b61088e2d7436782890c22151424e8018812b025432a809d014f1d3c21f409d888e283c04e8a770b6e1af430586fb093a106414186610c7621b4388884904264e5c524835727310276144863b042a111c30585650df610649ea94e6812b283c31b87250caa285c3a78c790b6e22a442e92450e4227ba048c33101ed021e3a281ae80cf12744074015898a058c00a404f893a1e6a025c0ab033500de110940c800318bc00086550c521b74027835f0c5e112c01b81e5054a12940258b690912063416a404b86be013c37f944b0c5e00dc0f284a51bf615cc9ff82cd075e012c05e8470809715cc2528dfb059a0ebc5c58434806f1bfc01b857306be0a9402780010caa18bc04e80670b9a512c07c84b12782029ca2a804b010e0b7478340878e6e13c4186404b8dfe0d7c003809d0c5e000402793c1014e03e4a258655096200dc2b980910096019c48785cd045a150407f90b91ec6145c8a184f3012a0b7469b8d6508e6021a048c90f1f6a04c201bc62f06be000432a804f013a019ca2580f92782029c9ff833328aa00dc1bc8090812b37e42ab8ef08123422c32a84b1286207142f980070caa180404a829900da049c16d838c806f0ccc1bc803680cf001c16581c927ae083c12b4037a89618bc000865501f212c49e080a7013a0d7c9ff833328aa019c01b8bb90392360c9fd838d16aa049c16d4067a89618bc000865501f212c49e080a727fe0ccc37f82cd0e86024431d82130a82055c7ba8e411ab6099c03385fd13dd03e69e0862f2896000432a86ff0ca602f43298551020e0054612842b153a0f8481d40bd844a03e2053c62f27fe5154a2580010caa1bfc24e89ef014e089405e865301f310bc16640bd8caa02f2053c9ef092603e204ed3c10c5e4ffca2a944b0002195437f80a7013a124c24e89ef01f3041c00a8c25017b06bc585409d809e000432a809d039209149c481b30c5e112c0c380ad01324ffca2a944b0dfe02f41418000817b19542e680bd1cee374c2589281073a194c23d82cc817b19543c78b1d0c7606bc30794e710da21ac3fd880921da51b45bd409d8c5e112c0c6835f0002195404e8ef71f450276317945506be112c0c682d5054a04040bc80010caa013c0c2944b1b9239b416583cd1b2e029c37f809d030e4f04199822d26e202f41e480f905560a0c1e540f98212065407c8d8d0f1e0a0c2878e70832b0a0c70e4109850638c207cc0f9051606846e540bd8caa372473681850e6e19549818f7505ba383c769404f86be18bc225944b0002195436d864f009e50e42d3930b080a44d49d99387074252a2027c04f2056193c36d835f0c5e112ca2580010caa1bfc05e9113021224c40ef82570406529a084c001009e40ac37f86db0ae6512c1af862f0caa02f488981090263097411281068213512c37f86db0ae618bc1af80010caa013c81580bd2226029c08340bd8db642e46c180bd0ae6509c27790fa817b4fec36440958586372405e8192809f))))) (q (q (q (ReplayFast.packedGroup 6 0x32fa022c5690ace3ea201ac035187a32ec0228bed003e302402980f501f1014e65d8035187a01145f6805302d6040460f4053803e3024021856b0ad24e943ca8757005e03fa028c56b0ad21c7a022c555198e007c60480ef00620fe4021856b0ad2159c43888ff0f2a32dc3ab8cc3030e2ef403e807f17ae320460f40358ab632ea019c5690ace0f5a005c5690aca002c0228cbf07ea04e41de8bed0066011465f800b198604e45f6801f1812159c0bb8c1f01ea014401a8cb680a34e948968fa4806b014c0058045197e04e45f685690aca0fd41de84371986060c61e801f181205dc60f80f5006a010c028856b0e7a10047138bd709662ef468d808101d61d5c3a98c830eca1dc413c80a480a7002c0228cbf02722fb42b4856507ea0ef421b8cc3030630f400f8c0902ee307c07a856708ca002465b873d12ca2f5a022c053197610340228261187901160298cbb081a01148708c9a808b014c65d800b0ad215940228437077a0fdc6658393017e320a022c05319760e4c0228c8280a7002c2b4856507e60ef40298bed198610ec5de8187187a007c60485690ace23fc65b855909c6331a029c00b0ad215940a58f7319960fdc1de84cf006501162928cce807b05dc60f4033997610ec012cbbd031a330a005c7f90fe21f943db877d0f2200941f4805b07ea0fcc1fb83eb197e32ec6658cb70066320c0058bed007a037c0728bd7177a3dac133846518da4dec014859a807b007c604856b0ace052c1728cfb19361f9c636400b803e002c6044033804a0fac65b83f719960fcc65d83e90fe21df433b8cc317be37146dc8465177a3dac5eb4025804a30f43f88793003e30240198cbf00aa2fb40a5804501a60354094803d190632ec6368c1f022a1a7c64d404580aa2fb401a87e5003e3024021805100ba011464181f903e6055c64d4045803e302402180510fca00d402e81e9006632fc02a8bed0296009461e87f10f261ff43f985690ace0cdc65d804517ae0374685876d082232dc66583d5164e07dc2328c6d18ae42ec84e8c1f05b2172a022c033197e01545f6814b0fde1dd43f887fd006a014c65b804501c629cc5de40538ad2159c02940558fe21e4c00f88711811014e23583d48067009461e87e50f22007c604803317da03bc2688112807b03340b98bbc80671fc40128c3d0066307c0bb8cc280671e4c00f8f81181100963f88035006600f465f84d1004a2fb201ec7f90f6e00f43f287f1006a007c604804300a215ac2b485ed0186039c06d80e100ba320c5eb8bbd03f207cc03e8c9b18ae1d4c16180ef17d901163f287f9003e302402180510aca100c3b681e900ba035c6418f13040e31b418b8c56807b007c604856707ea0fcc1fb83eb197e32ec6658cb7029e03a421c83c7104a31b464d8d7518ad00ce3f28791003e3024019921517d900ce3f88035004b007c60480430ad615a40bf816b177a307c03f80f50ea5007e0128059007a00940448c1f01e2007c65980510ace00cc3ff8fa5196e13ac65f84d1161204e2019c03d004a022460f80f1003e32cc01a856b0ad21fcc09c8cbf09d632dc0238cc30eae01fc0c38bbc804b30f401e87cd17da007c6598567004a32fc1fa85570246331c3f887fd09ee096c65b4025806623ac65d401f804a32ec00f8c3d0067156c2ac8cbf09ce331a00fc03d0f9a44dc019801f199500ce01e87cd17da00c40198c83004a32ec06b85690ace15940fd83fb0cae04c42df8cbf10aa15543fe8cc707ae13dc65b401f803e009c5d5839709920a0416286e1261d00e62ac8cc6804b00942378cbe804b101c0198c83007230f4012805302860112029c03d0f9a018484380e5032501161c98c9a804b07a4039806f007230f42038033190600f42b58569210e049c3e68c1f003e03b40828bed004a00c464d83551786332c63683fd008a02ec5b28bd701021d4a01cc4070066320c01e80510ad615a40a08c19011203a40f48c1f226e1f3400f80ed020a2fb4018802519360d545e18ccb18da0ff402280bb17ae03240408f20804b007c0f48025199610e4636826701762f5a012c01f080e2eac2b4856707fa049442a88570ffa1eac1eb8137196e330c62b8025089a160a019c0331986333c22680a8806700e461e8cbb0066156c65f4033807230f40298c9b1976051420480331996083c649812f17ae038c5de856909ce13ac6638cb71e0a1e149934033828a03540fe803318ae081c03080e3177a00bc098403383fa00cc098403980aa32fc2048039019e04cc665820718da315c2b2808d062e200a02ac0e70282014c64d8cbb00a20fe402a8f1300c231b40f4820f040e01146658c57024a00cc42d883900ba22140658bbd25e62f5a02ac3f90ad2159c20583ff199632dc0928f8f10a9014e01e814327f500f602a8cbf021231b40298143020632cc01e81e903e207b46658c83025e06b4095403d826a2fb401881031966014c0a1810918da011402a8cbf05b201442b585690ace075c3dc87b30f6e20140af820902c6320c01e8cbb07f2486c3b38bbd0186032c76d8bd7196e47b423283d4807b101c075803c82c7014c0af820905b215ac2b3810918da075c3d9813517da00c40818cb305e232bc0228055197e01449c18cbb080e30641c58c3c82bf014c17682d5026b014c0848c6d05b215ac2b385650586) (ReplayFast.packedGroup 6 0x1c8c22480290952018405f80b7074606fc05940298a5612cc5d183a700ee05dc014916505a9014e03a800704ca0dfc8a88229044e041c302806d054e05740158fb900a603a4050806080a708a4113915102ba00ac0b2806d000e099484382a7020e18142fa80c50e0a014c253944b03ce154c3a588071c2d014e7dc800701860e0c2a983b109560184039805319ae0b3a061c4ff07c2079c36384b2814305ac0508b6c816f03f414080a184120b4203ac2a701d602eca69407380c212cc0e38053153901b6153800700ea03dc3708229044e041c13282230c0a0334036807301424544063814d239240d452d930f008605740158a9d076213d40f380b6814301d4003826506fd01d6066806d00ea0a9c00387051f0e0cf406780c306fe0284372807b16be07843318173088a508ca248f7c81870a9c03a806d019e030c06540cf854e0cf47c3940b027e2d7a066c06d00ea0a9c00386730cde031c0a480a105aa033406580730446089c8b28fe70e96113439140cd854e031c0a482d502860534036807501420c3c33786730cf201cc06280070e0a129c3a5872300861adc2b8819302a6032c11380f703964594366930b09fe15043a58019019a0ae42908e29097a20c443b8a42819b10f49ef897906e9032e1bf8f8681931c1415f82290055031e08c8b5e818b0a9c2de8b8f05a1030e0508dea817f080c0ff82ce8177083453840a985a20b5410482fe814b03ac93340a186360c74030408d98e20922044c1b305a902062b3863d0daa0c94431407d8c720132037c36513d501762948df305d1006e380801a80b70dc414f86d70c650166372811e80af149c050405583a62942029c4a71561014600382eb1d0500563818014808f28140f3404586d20752013c32f004d010e20f8b38807b1af444640398d5e09b201ac61500ad00ce15a8274805f461c7ef820507ca054427f82fd0ca212440ef86e1208601b469e4027866a0432012c6fb0bc1008e1828904803f1d2c36e8740802300446d2801f043e361a00fc0251bda008c0138dbd1d8600446d28ebf025a010c0c68d2f005e033403f908f003e3e048f887950f3214643b98f8906564bbc0f48437045a0a1429f8e630b420a52013c1771d85008e7618ded002236940bb8dbd01ea008c2718eb10a1215040968f810f2a1e640c687730f421fd4697807f06564bbc8f88159086e187428c82170a7e3d6426f8eaf05e63e94245863f05c5008e6f680271d8900460088ec5004637b40198145004637b40088ec50ab2133c75c40278ab2155c75c85bd1d7d008e0118ebf04663ae400885551d89008e7a48027004636f4697807f09d63ac40088ec508d200d475782f305ae4c1a01ac1411f2d009e91c8eb88023139c0088027006a34bc06882331d71009e0138d2f006b00d40084027804e13dc7584027808a36f401780531d263afc09e84f119a6011c1f780271f121e3401c91af1b0d00e622d87cc804f01146de807f00a63a4c008814103f207f401e80271cc63b1c01c81ad1d710116011801080733abc8be8c76806308b40c540279d2607d401340119bda014427384f71d6201140298039002234ba013c0271c49004675f83ef008e37b409d908f1d86377c24080311ab210dc226932d1d5e45f43ba87ef002100c67498d8700623afc2b080eb1d8e500c0fe8767105220e48be8ab11bee15d432a85c28073014c74980451b0e00c42738ebf09ee3ac41f780471bda014484792b31d863564229817b1b7a03c41c98e630ac23b1ca019377104e1e048be80392399014e66984fa80a3035406680c71d7234bc9598d58808b04fc07d84f119a6116c093403d827e03ec66981ef1c7e001c283401f87ea0ff41f7801f0aae3abc7638eb11d8a11344b6847d10361584a2484b0806b061c76140338aae3afa013ce9319a607bc0fc81fd1c7e398c0138ec6804b060c761402382e23b0a00fc3ef07ea3ac41d28eae80230e7c1f583ba8017082c2c093652415002600f8c0900662fb40778023197e4e943ca800b196600442b3802508ca002465b803d26d22ef2012c5690ad6007c604803317da03bc01280430eae002c6598011080e34ec5de807d19862f5c2269360804700cc0088045006a01445eb8023001632cc7a18b7e808b00d40058cb300224b942268cc2806b011465b801f181200cc5f685690ace119401a83da80a315a42b5801f181200cc5f680ef004a010c0118bbd00fa3d3a022c00b196600449b18cc2807b007c604803317da03bc01280110086119423f8bd7018a01f4028402380662fb400f8c09004600d6402879d10e1008e0058cb300224da465b931d004600d466583f10ad2159c1ea803988ca34ea01ac011001632cc997822d01ca00cc5f6801f1812476c62b89f10ad615940dc93a318da2eec64d40338066052c2678010806700440058cb3003e302465f8cc326c632dc1f780330306201461e879d1f0200f2013d20b004e0932008c011004b00c4017802517d9004665d8053187a00e40088cc302ee2fb401a8cbf1976007c60484e30089004660f801100fe2ef400f8c091976002c6598cc308ae06349858bed008b011465b401180a630f400f8c0901ea010c2b585690eae00443ca87a50b96014c61e801f181203d465d85e70d2a17a42ac815902b63e7c3f0851e80a7002c65980351eca)) (q (ReplayFast.packedGroup 6 0x2a426d8b0315a21b6414f8f5520d101b60038351054e116407b806d023d02ae0058049003a3b72054c24f1741023630e84190df60854067407380160124054807310f600241bc808c80e712f4069835d01562c0c56890690fbe20d4853854100e63ff48c38fdf0d6a427402940ab8a1a20b45598311230e14b49ce8f588153001c1a882a704e202a4671815302ee500413f88310366212401a86e1003a2e5ca7789cc81530a9c1a880070002193c77e80a90bea189c05f833c8153001c15383510db6047c0548351054e001c7b493c31dfa193c000815d02c20cd414880be81530d4415380071ed24f0c9a094a3056645cc38a815d0ad902360698087204d02161a8802506e9019673980ab1cb5017e24e80d3101e021c483401d8c4e0212005c00b06ba0074013c02513f100761ae8007003a2cb477e8009801228ea00ec35d000e034c00e8add010e3bf48558adb10162b5200ec35d01a60d0c008808713f9002e13d80dd00be001c005948504ca05d2005c00b01ba017c1ab84bd02a605dc5af802706ae0a9c05d940729a601947c3400b86ae037402c805f054e001c216802900160074046948504ca39ec7b980a8811b0d5c06e805f085a00a402c800b003a452c0bb8b5f05fe009e372809513f9002e1ab80290c42037402f84bd0002034c013815302ba05dc2a98df304fe19fc0058a9d01920acc032c36118ea27f2013c5d1000e0a9c37f838306ae00a40009485244245cc08f860504ca08a473d86a900a615ec00583b1057a045c0134059854e001c0c1817100b2023202fc2a7000e0d5c00086dd1dfa13940d1811f01ee0a4c3038377012605840bb806d020e2d7c0df82ff063e33540098737003b007402f855700c90376153800706ae000434b844b19c64cfc9a086210e6e0ddc04982930c0e3b9c8998dce813b047c08e81530139036e30e80d913c5035e79f841a81ab107c54c407580ea296424c8a6281a72d3c3a440158a9a0052068c3451e7a1d6c7e4868d0e1901fe30d8365068a086c43288431136224c44f819f0f7a3d4c3b0823d047651647e49069072a01fc15181f502b60c643e987a6817b3f7c05e9186819f18d49a185ce819b14343f440cb8df615f2063c2931dd6004a062c2930c5a004a05fc6e108b2098c03640b385be006203ec009148201f4521860d01663e644498f23252a274c05f807d14860024520860d1f32030e4498f231e8d02fe20f875c80fb02fc50484990c7201f432a80090ea2048452080c3137a02dc1a289e7045e1cec88a40c38692404a05fc07d0ca6195400487511482238c47282530bb6127c4f3407d93f2002452086550ea204842a0807d0caa00243a8854d024101f65119131142d0026000865500121d3c1294009800226f4a2589f90c1e0d7450b80bf0686085c0048b4f0186288c03e8a088187512c4fc860f27520adc51140bfa8960d740038001137a27e424e89e705be0a9c511841904fa054c36e811e816f0d6400840b38d86285a052c36b0626379a00ac6dd08620052050c879068a0d24528409785524f040e082cf04061aca049c34f02d6023615384cc80f3146c54286bb16b901de00382ba80df0db4037405f80be3742012c50d0d7e1b3c2a28025097a25e414e8b1b061e0b4440e945c80eb12745374073966e2d3200bc6cf0a8a12f425a850d12f21afc58d855f002e0e24046405d867a48842fa80c880a70b3c10886b28047014c153802900462e0c19e928d0e0a25ec675805d1c9d014e01182a700521a0c7b9845105a1008e01182a70176014c0a5807302ee0cf497b94d280e7014c01482a7000e1c14182898a80a700a44bd8023251a014c01f853f02ee015e1538167000e1c1419c833d24420a6c30280570e720b22029c023054e02ec003805305861acc0bb805880a7008c153915300524a3415382cf0482025c42f85811692010c29f4023854e0b4405d8029000e008c325887500e60c7c6e49415069a1894029867b1ed2174a039c2a705a202ec9df9415063d008e15382d50046217c0c94023854e0b4405d8007004644547c3941504ca0c7a011d28d00521c1419a802300e625ec2948553090a393a039c02919d6008e1bf8705000e0a9c05d82d100e61314014876900460c14a0582d903ce1b046da407385d60bfa014c0c5054e001c0148efd007e192c27285490dba131c29f80f7023e4e64029806d00e62d7c3e6807500362e8c23c855109fd01d615380070052139401f86dd023e192c2a480f72732014c0368efd0a7e01cc5af816b014a19bc6ef4073a80e08246e4913f00f22fca036c2a7000e0b3c2a7807680a70a9c00382e701e607042b193c080530314003806d0052014c9468073094a12541e08075246e12ac0494053805218941538053067a01b438286790afe4eec8899423038a03cc072817300c2116c6e482d080530a9c029833d1f0e01b406280070e0a00a425584af014219bc2bf874b0e4614ac2a983ab174613fc26382f9210d02860628053005203a425584af251a0a9c19e81650127154c29f8f10805300a40398075a51a0a9c029833d00da0314003870508b6125403d8093037e01d2049c3c100c248dc29f84a9121501ee382845b054e0cf47c3807b00ef06c403ac161020d01ce02980ca80531c1402982a7067a01b4333866f012615fc33980070e96) (ReplayFast.packedGroup 6 0x26b4079801d06820d144ec86190066006c599880d113642c2019c41f07c5006e36e86250c961c0400384ad00a603c42b9890f094a1324263810b07a200cc00d8197082a022c04c92f5015a10d422180610aa2124c1ee40f3803a0d04312864b016200dc05c83d901e30de400fd303003d007600e834513c902e626480b90071007600e806b86920d144d6401d803a124c3808345068203cc4ec81d90c6202c40788ae909322b7c035865301e903c61a280f313b202c431881d901e200742498341093203dc730929f0aa2386a07bc70911263fc425080b10c6207645718ae1140201ac7928277082a178c22e8ea9253e16a42d5902881eb108c730848d16c503ce24e801c81e30d14599401d81e2007430680f281e3183407880f3a07a2dc443540f18c1a3eec1a280f113b2076488d8ae881e318341a2903d10d61d6c59990b0809718c4889804b005503a61a2864501d2225c44986870e1903be24c84d881db154484040e984360dcc322872880d702c47f98659169206cc1d981b4803f49d400f807300ea01b403383b700c9007e93a80e9003e03b44e989c71386272c35d806a81db03b418980ee81db03b4077850d07362772076c0ed01df279c5048a230ef6285a076c6d30a22277c86989dc81cb3f4c3ad859e80d7107437184bd1391007e072806b003e0392074c0e50a82007a073c8d91365039636e873e80fb01f451d40e1810e0ddc1569193018d037e1a7802281bb44241a4827b20dd03663a7801106b2029a06bc0670a8601d2069c08900210286050817c80ab01540698af880ab01544058ae680ab015435d8f9b1136217430685b110e5034e02a86bb01a62b7487b8f9511362bfc488885d13c600b457384970d2216a41658a5681a7015429c88f92496150444a8ae680f3336c1c48ca88003000403c401f8002007a067c0011d2d0036000800c8193000471140bf80022e6a05dc0010f9102ce000874081570004a0440a980025072052c001210902860008a8e812b0004476408d800223a2044c0010e95021e0008750810b00043a640758002282a039c00113a901b60008a4080cf000451240658002286202fc00113d101760008a3680ab00045824053800214fa027c00113f5012600089be806b00045174033828e05fc7da9422804f000451e402180023a6200ec001014100660008a25144e277c02d89ca801f058486d400b85fa049a004ca450003512c007800b0012000400c801d10f6298a00cc00f0016034c85583d31476021c00c401d8016006443d800f001200040698a81147601d47e8880e8033003c0058009000221ec53a400f801200044d9800f0016002400089bd01a6021a007c00b2156001c004800101a6512c1ae94550ed617bc3048ff70a82003c1608a9715b22a0a007c6550012000406989ef14ba181c0108a588017003c19080190016002400086ff06ce19b441a801d289627bc02a94e30976116a00ec0190016003c1b38c7128960d74013400f8032002c0048001001e29541ae802514a1003e005801901660d5c0048001289600940078a650dca021463840198012000406989b4801f0d4404a400b801200044e040098012002c50d80d3001200644ee887b001e0d0c0008a1505120a4ca2589ef09621274032400f87a6285400083d30aa2085c0698a0f0df6006430882892012512c04789ef14261064067400b8012034c50785450032512c4f7800b15da1b3c1b68f288017085c1a18367165e31bc34c80d68013512c00480d31446002c35f850d06ba034c51386cf0c8a0db48ee80a51bce229c4e5830f10421b94231400b8002034c43d8087018900260048033001e002c02483770dca0d5c156804f000e007407b8b97006a01ea027c6e5090e007451840498dca09aa007c04900150026005803300920a94004835d001e085c1a1804f036e290c25e84190a3e20c441088330f7a187428686bf101e03347ea843b021e022411f404f842e187420c84bd009e147c6328832809f1b941a1821706ba187413d836501b21f743f5882308360e641ca868d0aae119a007c0330016012400380090c3a12f4007804f1602188458184870da2032457f400f809224f449d81b713c6003c58085f7096e2c0a027c28901190026005805d001221ec30e804f00a50176019800b00ba002643d800880bb06dc033887b00a714340698087105a42ac503403380161874039803310f6014c004805d13c6017c08d8aca80bb143443d80d3009e021c416881128aa42ac3138b3a80a700cc00580530dba007403689cd006b06cc01a405380660a9c1a8887b00e6001c00586dd04d60074036811f06c206cc0a98035280220cc4188f8b109253bc51d8859171100ce005804900e602ac35586cd00a60d4405480330176143402e84cb1399017641686bf097a53bc79a888307660ee47e98b8d167e50047d38a9d02a601745c940bb8c3a106437d80ba8153187420c86fb015202ee05d8ba081530d4425e8877106250040a993f080a702ac366800b0c3a01240398007097a02a42b38053036600d42f88627017e032606c8426817f187420c86fb0177126c5684053800e0d7480086cd0d5612f437d924105aa014ca038dc9031a4bac1e18fab19da14345818ad1172e0a7c72f90688157002c0248073097a1bec055816914621b1401a81b300da))) (q (q (ReplayFast.packedGroup 6 0x121c01a861f083210dc25e86fb0196109c14e88630592187419680488067010c03387010dba019425e8007007e1164027803300e601542a085430166008c03684c90122143479a83b3077200d430f8269057d01560198073007e013c032804300ce3c7c4188051909253bc03640338dba00ca023c493101e16bc02784a70045010e00d84c50e02116c006402393fe282403a80030046283436e802d11322124a7789c700670ddc031400393b6232446380750002008c506870113fe1b0c8c1889b1132224c3de882110923d4c2ed836505a6162450389c70d321a4c32586df0ae6001c504850d1e5a394426b84d5061e16a408783b3172216140d98a030006184c4f6901d1362070405c402380ea00663928019005a224c79180231e8e011c63992868047006401688991092008c50789cb29de288a011c02d11263c8c0cc4019803200b44498033055a3c8c26281652842008c30d8f471e461be42a085370c8a08549438415018100ce00c872522ee059400c402d8002460c8d28a168033000400c88a50eb6460c4ee8069141e107c02d89c8803300040218033005a1c947de8c6f003100b639280470059010e1b68fe1245a010c07489da808713142a58ffd0356107c4e7403380660004507816f143e3f8c8c14033800215140728069114a234a016c72500de00b407489de805b00040728fc080570d3c0084025906e064200ec0231382007400080250c1a18644dd89af137a1aec3868899112620847f889b3296603344d883b301da4bd47464025936600944dd80010046270400e870f1136217442988d91362194c2a8802b135600b44dc91870b5221ca016c9bb0c6a3bac81e847529ce124c1e78e1b135d00ae01189c1116e22d494b85db1359009601189c1003a000438788991042212401289b70c3e26f44d984bd11b226c492d89b90da20bda012c025136226f44d98023138215443ed86e71356023c4dc402580462704073801c804700040128023135d009601289b1249626d42a280251362492c4da802b005a26e436a8f33136500b68c3925b0b5226ec41789bc80573c043228001267226f2012c7250002009443e89b4804b270401289af29aa15044d980010186460a012c9c10002008e30c870f11263c8c9ed89bc803b26d420f854d1356006c00089ad098a50cc4d7919711263d4c19481530d71006e0b2800f8a6a0d3c02b400180360d041a4801d004600b40008025056a022438282a7277e44541a6800f0086014c01b80971b92501c049802b079a037c54e84b90aa6262a012ca5d14ca299c01289ee800300b40448023003a0004028805300663a9c949818880a30d2400e8001003600b41a0830f00aa45cc8ba82b302a605840ae85fb00b2289c1b6805080b301642a081e70a8a0f2401480a680b33ec48298835113a42c435d8f4715250156187836100a22a844e04051944e2a0c35d86cf15a641242198a691e6229fa000c00100360074011802d01124efc02182a7001e0d3488a87050692014c50780371b920f347778180806f001c17582ef0851000600d801d004600b404493bf0086054c1a69115000e1c14397803705d612ec00040438ce2014c0b58032806f006c00e802d277e02240118093006e014c019403781124efc04980df222a0d8455081530e5e3724a0384b900a62d045b7402d803600dc01686dd003a0d244de89b50d760fb201bc02d00460d244d7402d80360d041b786dd054e116404b800f020d008e00d8341054e00b41118631056a08bc427800f1fe617e40e281c10056008c36e888108b20ea494d40238446213c0e2822f0bf23fcc88a8631069a4efc382808928f6243c7da802321720a64075929b221e327c0bb8050805b006c016803f010e031a016c02d0112006c1a0803700b2008a01bc01d069226d401b8349068227042a28025166229d201bc349137900b600d8705003a0224016845b09761b94153800706920d0401b8a83013a2a4a01bc08900360a9c003801d0e0a0d241a0802d05b21b9422d826500f6047c26384c90366058401581a5038606a44db809b1c9205b40da85bb0b5a075c3dc88051f4a3be41c18f1503ce06dc2428a80805b0d048bb809300463854019943d0145007600d834105c2059402b80428037006c1a289eb068a0074016854513bd00b6016806b068a018401b8aa11696276457681d900aa3bea030c345003627aa01bc345005a00745078af708be0e3c88640339d7a3852016c01b00dd007600d801d083e3ef200ec01b068a00cc58180610d8600cc035801d068a0d0401b89d90c323f944f18345039e00b457240378c4a07640588539006e191411585410e5a22943ad8b9f15f90186019834515d900ce1a2803313b901563098ae88067006c019801d00d60d1402a8aff0fb6107c5524055859607642d485c513b2278c30c86d1046100ce35d801d00d60d1401982cb03b217144ec904913c500ce00e80330d9e1aec1a284331e5a107c2ff40338d9e1aec03583450682184c91487db1df610cc44c85471e5a03548bd81a713b10076035801b068a00740198b0115d60f7c8cc88a50eb643dc4ec81d9173e2bea019c01d00d6006c1a2803315e223cc417943b15d100ce306801d0d760d1400d8f9911263c8c3f6850d00a900761a2801b160628ec599911d083e2a8a00dc349068a) (ReplayFast.packedGroup 6 0x3ad436e8459033a2d4426e8e0880130d3c0068004800f0014000800900260a9c00380170a92014a004c0090016009400f89e30c9e03c200fc0250e4a001400083790c82007c981802f0506009a004c025001600141ec841f0976277c016805313ba226c44984370d863e2c7f8847700464c0c06785510ca6023c1b0803913c600cc3208008804b002c00cc005003227aa00bc01b007d002e00580890075002e01a8005004a234446a85db004a00ec01a8017001600cc002800114461aec152836506b200f450e802d141e184c06888990a1a53244418821005100960028001006e1504012901f0aa2008c2478fc8806f00ec00b8035001600cc01b82a5000a00041ac8ec1004a407c1b28fc91d56123c39a8023016a00f40218052806f1b7c2a18023241a194c002870106b20f6405a804b006e1a84083403b801600cc0028001016d00d620f8017800a000401a801705a500d60028035064200ec01780f0807722ec45e85db000900d600c89d6802f001436186bb142d002e01a8005001600640028a1b0bba275a005c321006a0df40378005042e186c00080190dca286c36191832346210c13d800b1332037414e819d03660264187871d24ca005c11b823500f201dc2788edf0192010201ac005042e186c0008035142e1aec4d3923b113627241ec82a5008e12ec1b2827b1332005c38e8099031e107c507924d004600ec2a889ef011e31945094035800a186c00086c32306224c44f8f530ec200d41b2827b00162664a2c80dd002e401c0fa810f033e3d9c286850b0aae01fc47291310f05011e0108030806b001419084bb0d320f647ba91a280531a6414e86931471005e10b800104f6002c0d9889f0ec2224c7a98327072a0a746524005800a01b4367928700da00a404a808d000a00d420f8067002e019201ac00506da22a442e8055006a012405f8611008e197424c8022806b013402f800500da46041a68034808f3c6405e8046809b015c033804f000a01440264057883e00a2027c15300b2013c02b8065097a016c4528fd30a3e1464052800480b3016c03680650d7e054c45388211152212c02a80050d9e00a437c80591e6e019c25e8fcb0a82023c02e917f21a2020414e80350c3a1a14024405980ca01b402c800480b701b403286bf11561d7c45388491042229400286cf0052025404685e70106107c03393d902aa108428e82a10eae3cb400e850d20c2157c3b190a880b3222c0114057a456019a02ac645000901461b38004809b38a4032402980ca01cc0148051114d00a67f580048037195400d40038052000a01fc03f0005012e1a58002808f195405d40458f96000a021c0af000500f612580028077408c001402f8c96000a013c00501de008a00dc08721561c94001863b000a01f401186bb09320a0c00d401d8d7e033200dc0010bc9003e0009208801b0004069400380062852004c4251331000e01386c30012000416989d1005a224c7a9800f06423fc47e48699083e288423b800d0005003e004800f004e000406c400f81d2009a004c027000200240a9801b003a003c4f2401d8036009c51086f31126021c25e8ff108ee42ac011401b804e1b0c042870d0022224c791802f0036021400e83530332031200dcaf51602151400d402f87be009c361870d11263c8c7a38a3e803b0d4c053401b9e8e2c02004c00907be009c4f286f311263c8c7a3801b147d00260138a21007627944fb86f316ea224c3e18ff10a424f842a0803d00121054329930314c2127c01789d1003a4084519403d87be3f42004cfb7147d00160028008806700740244013811200aa005c61b00020d1c80e868d1f9a1eea002c0330156002c42e80270c7601b400292590069001601980ab010e004c050800b1f16009c31d862b007a16a405d94390c9e409c08881cd06c2038c002827300be084c8c7909d20ad00f601980870142002c42e802710e6183c0ec804e801700cc013800b0932008c006c0872155002e019803d001a0384021800b0036019a005c0730a8200cc013863b0a86008c005805d0472011401a85a9059601247d687c12041002e7fe83e51fbe054401784c909fe002c0678423226e01c2021c6dd0a820cfc90680d6801b00f400680670a86008c36e85411f3a00cc043400d883e003201ec84100ca1574286806c806701b4019800d007a1afc032403d808e00cc05482d90086019c01e8551004610742a0870100ca14347ea8947000e0f64152830509e236a2023c2d9007a010c0338551004610742a087010e6e001c1ec82a5060a0194278850d1faa251c6d9403d80ca001c380804300ce00cc036800d0dbe015c28682a5007a15942b38d07006a017427494c6807b1c04019800d0dbe15cc021806700da14340548057008e017c10d8ff9097a00f402e808f004620b48518647009a01540278833106e18243498f8b203e106ca2b85890092131c26486750682012a02ac6bf097a3f1c8518647009a0ecc4188ca1109200d42bb86ea807b010c033806d0a1a00cc00687010dbe015c023805f043612f4368864100aa013c02c80af006a008c01e90d72145016631186d1097a109c42980590046428c423883080b31c0470d8461050e3f3a02bc05f043612f42a181b70046159c3688641000e0154027862308c2105c0578fcf084e0f3c2d491c280ab)) (q (ReplayFast.packedGroup 2 0x2264449882110923fc400a86dd13be2774a7794b3003a270c01183b30aa2011404789d914f2036ca1380328007000400580050c26186430d89e113b207640194001800a0004001801b076a00aa001c007000a00041a780110006002475a800d1bd2027c7608555228e3aea006c007069e000c00280010012) (q (ReplayFast.packedGroup 1 0x44f3800500061834007889b10ba00840058001006200cc9e6887328762782001c00b00020064000800b13ce000c3808001000e002c002800f1136) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31638 : (runProg 6 (evenMask 217) (s31638,get4 s31638 0) p31638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R (R Z5004 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1851 68),(R Z6166 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7475 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3858,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5168,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2012,Z6450,Z2012,Z2012⟩,⟨Z2909,(R Z7681 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z422 65),Z4176,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5583,Z1387,Z1387⟩,⟨(R u107 Z2238 107),Z6666,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7837 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4648,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1607 32),Z5834,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2602,Z7080,Z2602,Z2602⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R Z5032 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),Z6254,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),(R Z7511 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3880,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1253 57),Z5427,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 Z2047 48),Z6502,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2932 121),Z7720,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4364,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1447,(R Z5695 u124 124),Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R Z6792 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3208⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4724 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u1 Z1666 1),(R Z5867 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7237 u64 64),Z2661,Z2661⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1103,Z1103⟩,⟨(R Z1945 u46 46),Z6314,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7599,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z4066 u15 15) u79 79),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u90 Z1326 90),(R Z5485 u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u57 Z2100 57),Z6550,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),(R Z7763 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4472,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1500,Z5743,Z1500,Z1500⟩,⟨Z2401,(R Z6900 u64 64),Z2401,Z2401⟩,Z3260⟩,⟨⟨(R u90 Z895 90),(R (R Z4920 u15 15) u79 79),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1738,Z5994,Z1738,Z1738⟩,⟨Z2690,Z7365,Z2690,Z2690⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨Z1975,(R Z6386 u46 46),Z1975,Z1975⟩,⟨(R Z2885 u64 64),Z7650,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4108 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,Z5534,Z1358,Z1358⟩,⟨(R u107 Z2219 107),(R Z6598 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z7795 u64 64),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4560 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,(R Z5778 u106 106),Z1553,Z1553⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z7015 u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3339⟩,⟨⟨(R Z966 u87 87),(R (R Z4973 u15 15) u79 79),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u107 Z1802 107),(R Z6100 u64 64),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u53 Z2726 53),Z7445,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z6193,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z7479 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1197 32),Z5182,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2025,Z6462,Z2025,Z2025⟩,⟨(R u57 Z2916 57),(R Z7686 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4188,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨Z2242,Z6678,Z2242,Z2242⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7841 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4682 u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1612 32),(R Z5854 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2609,(R Z7144 u64 64),Z2609,Z2609⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z5042 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z6270,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z7551 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3884,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5446,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2062,(R Z6520 u46 46),Z2062,Z2062⟩,⟨(R u121 Z2937 121),(R Z7731 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,Z4376,Z546,Z546⟩,⟨Z1470,(R Z5702 u124 124),Z1470,Z1470⟩,⟨Z2325,Z6824,Z2325,Z2325⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z840 65),Z4732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5872 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7260,Z2666,Z2666⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z5092 u106 106),Z1113,Z1113⟩,⟨Z1952,Z6330,Z1952,Z1952⟩,⟨(R u117 Z2833 117),(R (R Z7629 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4079 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1331 90),Z5498,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6558,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7775 u64 64),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4500,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1515 32),Z5749,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2415,(R Z6945 u64 64),Z2415,Z2415⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u90 Z908 90),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1762 u106 106),Z6010,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2699,(R Z7422 u64 64),Z2699,Z2699⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1137 23),Z5140,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1982,Z6402,Z1982,Z1982⟩,⟨Z2894,(R Z7659 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4113 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1367,(R Z5545 u106 106),Z1367,Z1367⟩,⟨(R u107 Z2223 107),(R Z6614 u46 46),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3072,Z7806,Z3072,Z3072⟩⟩,⟨⟨(R Z651 u79 79),(R Z4576 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5782 u106 106),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3353⟩,⟨⟨Z970,(R (R Z4977 u15 15) u79 79),Z970,Z970⟩,⟨Z1818,Z6122,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z7449 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1864 68),(R Z6218 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z7483 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5189,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2029,(R Z6478 u46 46),Z2029,Z2029⟩,⟨(R u57 Z2921 57),Z7694,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4323,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u32 Z1399 32),(R Z5667 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2258,(R Z6694 u46 46),Z2258,Z2258⟩,⟨(R Z3183 u46 46),(R (R Z7845 u46 46) u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z698 78),Z4692,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1620 32),Z5858,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2623,Z7173,Z2623,Z2623⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,(R (R Z5046 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1914 117),Z6286,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),Z7572,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3903,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1277 121),Z5460,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u112 112),Z6534,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2942 121),(R Z7753 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4400,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1484,(R (R Z5714 u106 106) u124 124),Z1484,Z1484⟩,⟨Z2344,(R Z6852 u46 46),Z2344,Z2344⟩,Z3243⟩,⟨⟨Z859,(R (R Z4910 u15 15) u79 79),Z859,Z859⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨Z2671,(R Z7282 u64 64),Z2671,Z2671⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1118,(R Z5105 u106 106),Z1118,Z1118⟩,⟨Z1963,(R Z6346 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2844 117),Z7640,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4089 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1337 90),(R Z5507 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2151,(R Z6566 u64 64),Z2151,Z2151⟩,⟨(R u57 Z3001 57),Z7784,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4516 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1533 90),(R Z5762 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u107 Z2444 107),(R Z6981 u64 64),(R u107 Z2444 107),(R u107 Z2444 107)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u23 Z928 23),(R (R Z4962 u15 15) u79 79),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1771,(R Z6026 u64 64),Z1771,Z1771⟩,⟨Z2715,Z7431,Z2715,Z2715⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1148 23),(R Z5145 u124 124),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨Z1990,Z6414,Z1990,Z1990⟩,⟨Z2901,Z7673,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4118 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5550 u106 106),Z1373,Z1373⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3076,Z7818,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z682 78),(R Z4585 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,(R (R Z5786 u106 106) u124 124),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3372⟩,⟨⟨(R u4 Z980 4),(R (R Z4994 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6134,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7461,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u53 Z1879 53),Z6238,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z7488 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z3876,Z228,Z228⟩,⟨(R (R Z1233 u87 87) u96 96),Z5420,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u48 Z2038 48),(R Z6492 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2928 57),(R Z7701 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4340,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R Z1418 u26 26),Z5681,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2295,(R Z6710 u64 64),Z2295,Z2295⟩,Z3204⟩,⟨⟨(R u78 Z703 78),Z4705,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5862,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2646,Z7197,Z2646,Z2646⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,(R (R Z5050 u15 15) u79 79),Z1093,Z1093⟩,⟨Z1928,Z6302,Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z7582,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4052 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1317 90),(R Z5471 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2082 u112 112),Z6542,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2946,(R Z7758 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),Z4416,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,Z5730,Z1496,Z1496⟩,⟨(R u78 Z2383 78),(R Z6873 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3256⟩,⟨⟨Z887,(R (R Z4916 u15 15) u79 79),Z887,Z887⟩,⟨Z1729,Z5982,Z1729,Z1729⟩,⟨Z2680,Z7297,Z2680,Z2680⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1124,Z5127,Z1124,Z1124⟩,⟨Z1971,Z6362,Z1971,Z1971⟩,⟨(R Z2880 u64 64),Z7645,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4098 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5526,Z1341,Z1341⟩,⟨(R Z2161 u46 46),Z6582,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3014 57),Z7788,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4544 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u90 (R u78 Z1543 78) 90),(R Z5774 u106 106),(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨(R u48 Z2463 48),(R Z7000 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3323⟩,⟨⟨Z947,(R (R Z4967 u15 15) u79 79),Z947,Z947⟩,⟨(R Z1790 u43 43),Z6070,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u53 Z2721 53),Z7439,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1183 23),(R Z5155 u106 106),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2004,Z6430,Z2004,Z2004⟩,⟨Z2905,(R Z7677 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z404 1),(R Z4149 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1379,Z5565,Z1379,Z1379⟩,⟨(R u107 Z2234 107),(R Z6650 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7829 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4626,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5824,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2576,Z7068,Z2576,Z2576⟩,Z3378⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1836 4),Z6150,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z7468,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z5006 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1853 68),Z6170,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),Z7476,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3859,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5169 u124 124),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2014,Z6453,Z2014,Z2014⟩,⟨Z2910,(R Z7682 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z424 65),(R Z4178 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z5585 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2239 107),(R Z6670 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7838 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4676,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1608 32),(R Z5836 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2606,(R Z7081 u64 64),Z2606,Z2606⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z6258,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),Z7526,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3881,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5428 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u48 Z2050 48),Z6510,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2933 121),(R Z7722 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4366,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1450,Z5698,Z1450,Z1450⟩,⟨(R Z2319 u46 46),Z6801,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3209⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4726 u124 124),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u1 Z1668 1),Z5868,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2662,Z7242,Z2662,Z2662⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z6318,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R Z7604 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R (R Z4068 u15 15) u79 79),Z334,Z334⟩,⟨(R u90 Z1328 90),Z5487,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2102 57),(R Z6553 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2952 57),(R (R Z7765 u46 46) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4476 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1502 32),Z5745,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u48 Z2403 48),(R Z6916 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3263⟩,⟨⟨(R u90 Z899 90),(R (R Z4952 u15 15) u79 79),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1744,Z5998,Z1744,Z1744⟩,⟨Z2692,(R Z7369 u64 64),Z2692,Z2692⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1132 23),Z5134,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1976,Z6390,Z1976,Z1976⟩,⟨Z2891,(R Z7651 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,Z5536,Z1363,Z1363⟩,⟨(R u107 Z2220 107),Z6602,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3040 121),(R Z7796 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4565 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1554 32),(R Z5779 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7021 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3341⟩,⟨⟨Z967,(R (R Z4974 u15 15) u79 79),Z967,Z967⟩,⟨(R u107 Z1805 107),Z6102,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2728 53),Z7446,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R Z5010 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6194,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z7480,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3863,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),(R Z5184 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2026,Z6470,Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R Z7687 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4314,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z5660 u124 124),Z1392,Z1392⟩,⟨(R u48 Z2253 48),Z6682,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u64 64),(R Z7842 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4683 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1614 32),Z5855,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2610,(R Z7162 u64 64),Z2610,Z2610⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u87 87),(R (R Z5043 u15 15) u79 79),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1909 117),Z6274,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z7556 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z264,Z3885,Z264,Z264⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5448,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2066,Z6526,Z2066,Z2066⟩,⟨(R u121 Z2938 121),Z7738,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4384 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z5704,Z1471,Z1471⟩,⟨Z2330,(R Z6828 u64 64),Z2330,Z2330⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z4906 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5914,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z7264 u64 64),Z2667,Z2667⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z5094,Z1114,Z1114⟩,⟨Z1954,(R Z6334 u46 46),Z1954,Z1954⟩,⟨(R u117 Z2834 117),(R Z7631 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4080 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1334 90),Z5499,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u121 Z2126 121),Z6561,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R Z7781 u64 64),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4504 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1525 u14 14) u26 26),(R Z5750 u124 124),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨(R u107 Z2438 107),(R Z6958 u64 64),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z913,(R (R Z4958 u15 15) u79 79),Z913,Z913⟩,⟨(R Z1763 u106 106),(R Z6014 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2705,Z7428,Z2705,Z2705⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1141 23),Z5142,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z1984,Z6406,Z1984,Z1984⟩,⟨Z2895,(R Z7666 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4114 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1368,(R Z5547 u106 106),Z1368,Z1368⟩,⟨(R u107 Z2224 107),Z6618,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3073 u64 64),Z7810,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4580 u106 106) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1560 32),(R (R Z5783 u106 106) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7031 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3355⟩,⟨⟨(R u4 Z973 4),(R (R Z4978 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z6126,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7450,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1023,Z1023⟩,⟨Z1865,Z6226,Z1865,Z1865⟩,⟨(R u53 Z2758 53),(R Z7484 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5191 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7696 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4324,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1401 32),(R (R Z5669 u106 106) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u48 Z2259 48),(R (R Z6698 u46 46) u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3196,(R Z7847 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u78 Z699 78),Z4696,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1623 32),Z5859,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2634,Z7193,Z2634,Z2634⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,(R (R Z5047 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R Z6290 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7574 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z277,Z3950,Z277,Z277⟩,⟨(R u121 Z1279 121),Z5463,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),Z6537,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2943 121),Z7754,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4406,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,(R Z5716 u106 106),Z1485,Z1485⟩,⟨Z2345,(R Z6855 u64 64),Z2345,Z2345⟩,Z3244⟩,⟨⟨Z864,(R (R (R Z4911 u15 15) u79 79) u106 106),Z864,Z864⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2674,(R Z7286 u64 64),Z2674,Z2674⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1121,Z5109,Z1121,Z1121⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨(R u117 Z2846 117),Z7641,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4090 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1338 90),Z5508,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2152,(R Z6568 u64 64),Z2152,Z2152⟩,⟨(R u57 Z3003 57),Z7785,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,Z4524,Z599,Z599⟩,⟨(R u78 Z1534 78),(R Z5763 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6983,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3317⟩,⟨⟨Z932,(R (R (R Z4963 u15 15) u79 79) u124 124),Z932,Z932⟩,⟨(R Z1787 u43 43),Z6042,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2716 u124 124),Z7432,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3831,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1151 23),(R Z5149 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1995,Z6418,Z1995,Z1995⟩,⟨Z2902,(R Z7674 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4120 u15 15) u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,Z5560,Z1374,Z1374⟩,⟨(R u107 Z2230 107),Z6634,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3077 u64 64),(R Z7822 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u23 Z1568 23),(R (R Z5787 u106 106) u124 124),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7038,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3373⟩,⟨⟨(R u4 Z982 4),(R (R Z4996 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6138,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7462,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u53 Z1883 53),Z6246,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2762 53),(R Z7500 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3877,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1234 u96 96),(R Z5421 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u48 Z2039 48),Z6493,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2929 57),(R Z7704 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,Z4352,Z493,Z493⟩,⟨(R u90 Z1422 90),(R Z5684 u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2308,Z6721,Z2308,Z2308⟩,Z3205⟩,⟨⟨(R u78 Z704 78),Z4706,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5864,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2649,Z7199,Z2649,Z2649⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1098,Z1098⟩,⟨Z1937,Z6306,Z1937,Z1937⟩,⟨(R u53 (R u23 Z2810 23) 53),Z7586,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4061 u15 15) u79 79),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u90 Z1320 90),(R Z5472 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2083,Z6545,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7759 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4417,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,Z5739,Z1497,Z1497⟩,⟨(R u78 Z2384 78),(R Z6874 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3257⟩,⟨⟨(R Z888 u26 26),(R (R Z4917 u15 15) u79 79),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1734,Z5986,Z1734,Z1734⟩,⟨Z2681,(R Z7342 u64 64),Z2681,Z2681⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3799,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R Z5128 u106 106),Z1125,Z1125⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R Z2881 u64 64),Z7646,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4100 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,Z5528,Z1346,Z1346⟩,⟨(R Z2162 u46 46),(R Z6588 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7790 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4548,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u90 Z1544 90),(R Z5775 u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u48 Z2472 48),Z7003,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3331⟩,⟨⟨Z952,(R (R Z4968 u15 15) u79 79),Z952,Z952⟩,⟨(R Z1791 u43 43),Z6078,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u53 Z2722 53),(R Z7440 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3593⟩⟩,⟨⟨⟨Z175,Z3839,Z175,Z175⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5156 u106 106),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2005,(R Z6434 u46 46),Z2005,Z2005⟩,⟨Z2906,(R Z7678 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z415 65),Z4166,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5573,Z1381,Z1381⟩,⟨(R u107 Z2235 107),Z6654,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7833 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4628,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5825 u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,Z3380⟩,⟨⟨(R u4 Z989 4),(R (R Z5000 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),(R Z6154 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z7472,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z5007 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6174,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z7477,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1193 32),Z5171,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2021,Z6454,Z2021,Z2021⟩,⟨Z2911,(R (R Z7684 u46 46) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z427 65),Z4185,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5586,Z1389,Z1389⟩,⟨(R u107 Z2240 107),(R Z6674 u46 46),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7839 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4679,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1609 32),Z5837,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2607,(R Z7117 u64 64),Z2607,Z2607⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R (R Z5034 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z6262,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),(R Z7530 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3882,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5430,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2053,Z6514,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z7724,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4367,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1464,(R Z5699 u124 124),Z1464,Z1464⟩,⟨(R Z2320 u46 46),(R Z6805 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3211⟩,⟨⟨Z811,(R Z4728 u124 124),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5869 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z7256 u64 64),Z2663,Z2663⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R Z5056 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1949 u46 46),Z6322,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7617 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4076 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1329 90),Z5495,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6554 u46 46),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2954 57),(R Z7767 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4482,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1504 32),Z5746,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u48 Z2404 48),(R Z6931 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3292⟩,⟨⟨(R u90 Z901 90),(R (R Z4954 u15 15) u79 79),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1760 u106 106),Z6002,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2693,(R Z7387 u64 64),Z2693,Z2693⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1134 23),(R Z5135 u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨Z2892,(R Z7656 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4111 u15 15) u79 79) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,(R Z5539 u124 124),Z1364,Z1364⟩,⟨(R u107 Z2221 107),Z6606,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),Z7803,(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4568 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R (R Z5780 u106 106) u124 124),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7025,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3351⟩,⟨⟨(R Z968 u87 87),(R (R Z4975 u15 15) u79 79),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u107 Z1808 107),Z6110,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u53 Z2729 53),Z7447,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R (R Z5011 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1862 68),Z6202,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z7481,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3864,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1221,Z5186,Z1221,Z1221⟩,⟨Z2027,Z6474,Z2027,Z2027⟩,⟨(R u57 Z2918 57),Z7691,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z436,Z4316,Z436,Z436⟩,⟨Z1393,(R Z5664 u106 106),Z1393,Z1393⟩,⟨(R u48 Z2254 48),(R Z6686 u64 64),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7843 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4688,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1617 32),Z5856,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2611,Z7165,Z2611,Z2611⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1076,(R (R (R Z5044 u15 15) u79 79) u124 124),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z6278 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),(R Z7566 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3886,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1274 121),Z5449,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2068,(R Z6530 u64 64),Z2068,Z2068⟩,⟨(R u121 Z2939 121),(R Z7740 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4392,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R Z5706 u124 124),Z1473,Z1473⟩,⟨Z2336,Z6843,Z2336,Z2336⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z4907 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z7271 u64 64),Z2668,Z2668⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5098,Z1115,Z1115⟩,⟨Z1961,Z6338,Z1961,Z1961⟩,⟨(R u117 Z2835 117),Z7638,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1335 90),Z5502,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u121 Z2128 121),Z6562,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2999,Z7782,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),Z4508,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1531 90),(R Z5751 u124 124),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u107 Z2439 107),(R Z6970 u64 64),(R u107 Z2439 107),(R u107 Z2439 107)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z917,(R (R Z4960 u15 15) u79 79),Z917,Z917⟩,⟨(R Z1764 u106 106),Z6018,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2713 u124 124),Z7429,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3828,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1143 23),Z5143,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1985,Z6409,Z1985,Z1985⟩,⟨Z2897,(R Z7669 u46 46),Z2897,Z2897⟩⟩,⟨⟨Z387,(R (R Z4115 u15 15) u79 79),Z387,Z387⟩,⟨Z1370,(R (R Z5548 u106 106) u124 124),Z1370,Z1370⟩,⟨(R u107 Z2225 107),Z6622,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3074 u64 64),(R Z7811 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4582 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5784 u106 106),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3357⟩,⟨⟨(R u4 Z976 4),(R (R Z4991 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z6129,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z7452 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1871,(R Z6230 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u87 87),Z5192,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u48 Z2032 48),(R Z6489 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2926 57),Z7698,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4328,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u32 Z1412 32),(R Z5670 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2266 u43 43),Z6702,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3198,(R (R Z7850 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z701 78),(R Z4700 u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5860 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2635,Z7194,Z2635,Z2635⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1088,Z1088⟩,⟨Z1919,Z6294,Z1919,Z1919⟩,⟨(R u53 Z2807 53),Z7576,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R (R Z4049 u15 15) u79 79),Z281,Z281⟩,⟨(R u121 Z1280 121),(R Z5465 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u112 112),Z6538,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2944 121),(R Z7755 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4410 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z5726,Z1487,Z1487⟩,⟨Z2346,(R Z6868 u64 64),Z2346,Z2346⟩,Z3246⟩,⟨⟨Z871,(R (R Z4913 u15 15) u79 79),Z871,Z871⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨Z2675,(R Z7291 u64 64),Z2675,Z2675⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3793,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1122,(R Z5112 u124 124),Z1122,Z1122⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨Z2859,(R Z7642 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4091 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1339 90),Z5521,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2157 u46 46),Z6570,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7786 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨Z1535,(R (R Z5765 u106 106) u124 124),Z1535,Z1535⟩,⟨(R u48 Z2459 48),(R Z6991 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3318⟩,⟨⟨(R u23 Z935 23),(R (R Z4964 u15 15) u79 79),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨(R Z2717 u124 124),(R Z7433 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1153 23),(R Z5153 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1996,Z6422,Z1996,Z1996⟩,⟨Z2903,Z7675,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5562,Z1375,Z1375⟩,⟨(R u107 Z2232 107),(R Z6638 u46 46),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3078 u64 64),(R Z7826 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4587 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u23 Z1571 23),(R Z5788 u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,Z3375⟩,⟨⟨(R u4 Z984 4),(R (R Z4997 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z6142,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z7465,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z5030 u15 15) u79 79),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u53 Z1885 53),Z6250,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z7506,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3878,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,Z5423,Z1235,Z1235⟩,⟨(R u48 Z2044 48),Z6494,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),(R Z7717 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4354,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u90 Z1423 90),Z5693,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2310,(R Z6730 u64 64),Z2310,Z2310⟩,Z3206⟩,⟨⟨Z758,Z4707,Z758,Z758⟩,⟨Z1659,Z5865,Z1659,Z1659⟩,⟨Z2658,Z7221,Z2658,Z2658⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R (R Z5052 u15 15) u79 79),Z1100,Z1100⟩,⟨Z1940,Z6309,Z1940,Z1940⟩,⟨(R u53 Z2817 53),Z7588,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4063 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u90 Z1322 90),Z5482,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2089 57),Z6546,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),Z7760,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4419,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,Z5741,Z1498,Z1498⟩,⟨(R u78 Z2394 78),(R Z6882 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3258⟩,⟨⟨Z891,(R (R (R Z4918 u15 15) u79 79) u124 124),Z891,Z891⟩,⟨Z1735,Z5989,Z1735,Z1735⟩,⟨Z2684,(R Z7361 u64 64),Z2684,Z2684⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,Z5130,Z1126,Z1126⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z7647,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4104 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,Z5531,Z1347,Z1347⟩,⟨(R u107 Z2216 107),Z6594,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7791 u46 46),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4551,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R (R Z5776 u106 106) u124 124),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7004,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3335⟩,⟨⟨Z958,(R (R (R Z4969 u15 15) u79 79) u106 106),Z958,Z958⟩,⟨(R u107 Z1796 107),(R Z6086 u46 46),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u53 Z2724 53),Z7441,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3840,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1186 23),Z5166,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2008,Z6442,Z2008,Z2008⟩,⟨Z2907,Z7679,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),Z4172,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5574 u124 124),Z1384,Z1384⟩,⟨(R u107 Z2236 107),(R Z6658 u46 46),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7835,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4640 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5831,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2582,Z7077,Z2582,Z2582⟩,Z3382⟩,⟨⟨(R u4 Z990 4),(R (R Z5001 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1838 4),Z6158,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z7473 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R Z5008 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1857 68),Z6186,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z7478 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1196 32),Z5178,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2024,Z6458,Z2024,Z2024⟩,⟨(R u57 Z2914 57),Z7685,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4186,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z5657,Z1390,Z1390⟩,⟨(R u107 Z2241 107),Z6677,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,Z7840,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z693 78),Z4680,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1611 32),Z5853,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2608,(R Z7136 u64 64),Z2608,Z2608⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R Z5035 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6266,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),(R Z7535 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3883,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5444 u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2059,(R Z6518 u46 46),Z2059,Z2059⟩,⟨(R u121 Z2936 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4368,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1469,Z5701,Z1469,Z1469⟩,⟨Z2322,Z6820,Z2322,Z2322⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5871,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z7259,Z2665,Z2665⟩,Z3447⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,Z5090,Z1110,Z1110⟩,⟨Z1951,Z6326,Z1951,Z1951⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7622 u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4077 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1330 90),(R Z5496 u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6557,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2977 121),(R Z7768 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4484,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,Z5748,Z1509,Z1509⟩,⟨(R u48 Z2409 48),Z6936,(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u90 Z905 90),(R (R Z4955 u15 15) u79 79),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1761,Z6006,Z1761,Z1761⟩,⟨Z2698,(R Z7410 u64 64),Z2698,Z2698⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1135 23),Z5137,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1981,(R Z6398 u64 64),Z1981,Z1981⟩,⟨Z2893,Z7657,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1366,Z5541,Z1366,Z1366⟩,⟨(R u107 Z2222 107),Z6610,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3060,(R Z7804 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z645,(R Z4572 u106 106),Z645,Z645⟩,⟨(R u32 Z1557 32),(R Z5781 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3352⟩,⟨⟨(R Z969 u87 87),(R (R (R Z4976 u15 15) u79 79) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨(R u53 Z2731 53),Z7448,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6206,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R Z7482 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1224,Z5188,Z1224,Z1224⟩,⟨Z2028,(R Z6477 u46 46),Z2028,Z2028⟩,⟨(R u57 Z2920 57),Z7692,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,Z4321,Z440,Z440⟩,⟨Z1394,(R Z5666 u106 106),Z1394,Z1394⟩,⟨(R u48 Z2255 48),(R Z6690 u46 46),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7844 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4690,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1618 32),(R Z5857 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2613,(R Z7171 u64 64),Z2613,Z2613⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1081,(R (R Z5045 u15 15) u79 79),Z1081,Z1081⟩,⟨(R u117 Z1913 117),Z6282,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z7567,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z3898 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1276 121),(R Z5451 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,Z6533,Z2072,Z2072⟩,⟨(R u121 Z2940 121),(R Z7747 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4398,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1475,Z5707,Z1475,Z1475⟩,⟨Z2342,(R Z6847 u64 64),Z2342,Z2342⟩,Z3237⟩,⟨⟨(R u65 Z851 65),(R (R Z4909 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z7277 u64 64),Z2670,Z2670⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z5101,Z1116,Z1116⟩,⟨Z1962,Z6342,Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R Z7639 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1336 90),Z5505,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2145,(R Z6565 u64 64),Z2145,Z2145⟩,⟨(R u57 Z3000 57),(R Z7783 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4512,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5752,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2441,Z6973,Z2441,Z2441⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u23 Z922 23),(R (R Z4961 u15 15) u79 79),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R Z2714 u124 124),(R Z7430 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1146 23),Z5144,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1986,Z6410,Z1986,Z1986⟩,⟨Z2899,(R Z7672 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4116 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5549 u106 106),Z1372,Z1372⟩,⟨(R u107 Z2226 107),(R Z6626 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3075 u64 64),(R (R Z7814 u46 46) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4584 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u23 Z1564 23),(R Z5785 u106 106),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3359⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6130,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7457 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z6234,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R Z7487 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z225,Z3875,Z225,Z225⟩,⟨(R (R Z1232 u87 87) u96 96),Z5419,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2033,(R Z6490 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7699,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z4332 u106 106),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u32 Z1413 32),(R Z5671 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6706 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3200,(R (R Z7851 u46 46) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z702 78),Z4704,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5861 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2639,Z7196,Z2639,Z2639⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R (R Z5049 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1924,Z6298,Z1924,Z1924⟩,⟨(R u53 Z2808 53),(R Z7577 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u23 Z291 23),(R (R Z4051 u15 15) u79 79),(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u90 Z1316 90),(R Z5467 u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2081 u112 112),Z6541,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2945 121),Z7756,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4412 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R Z5729 u124 124),Z1495,Z1495⟩,⟨Z2347,Z6872,Z2347,Z2347⟩,Z3247⟩,⟨⟨(R Z885 u26 26),(R (R Z4915 u15 15) u79 79),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1726,Z5978,Z1726,Z1726⟩,⟨Z2677,(R Z7292 u64 64),Z2677,Z2677⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3794,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1123,Z5114,Z1123,Z1123⟩,⟨Z1968,Z6361,Z1968,Z1968⟩,⟨Z2878,Z7643,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4092 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1340 90),Z5524,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2159 u46 46),Z6578,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3012 57),(R Z7787 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z619,Z4536,Z619,Z619⟩,⟨(R u78 Z1536 78),(R Z5767 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2461 48),Z6992,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3319⟩,⟨⟨Z941,(R (R Z4965 u15 15) u79 79),Z941,Z941⟩,⟨(R Z1789 u43 43),Z6061,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2718 u124 124),Z7438,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R (R Z5154 u106 106) u124 124),Z1182,Z1182⟩,⟨Z2001,Z6426,Z2001,Z2001⟩,⟨Z2904,Z7676,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z401 1),Z4148,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1377,(R Z5563 u124 124),Z1377,Z1377⟩,⟨(R u107 Z2233 107),Z6646,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7827 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4588 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1592,Z5823,Z1592,Z1592⟩,⟨Z2572,Z7053,Z2572,Z2572⟩,Z3376⟩,⟨⟨(R u4 Z986 4),(R (R Z4998 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z6146,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7466,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z5031 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1887 53),Z6253,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2780 117),Z7507,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z251,Z3879,Z251,Z251⟩,⟨(R u57 Z1248 57),Z5425,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2045 48),Z6498,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2931 121),Z7718,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4356,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5694,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2316 u46 46),Z6734,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3207⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4708,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u1 Z1663 1),(R Z5866 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z7226 u64 64),Z2660,Z2660⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z1101,(R (R Z5053 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1943,Z6310,Z1943,Z1943⟩,⟨(R u53 Z2818 53),(R Z7596 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R Z4064 u15 15) u79 79),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u90 Z1325 90),Z5484,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u57 Z2093 57),Z6549,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),(R Z7762 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4420,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,Z5742,Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u112 112),Z6886,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3259⟩,⟨⟨(R u90 Z892 90),(R (R Z4919 u15 15) u79 79),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1736,Z5990,Z1736,Z1736⟩,⟨Z2689,Z7364,Z2689,Z2689⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,Z5132,Z1127,Z1127⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,⟨(R Z2884 u64 64),Z7649,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4106 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,(R Z5532 u106 106),Z1349,Z1349⟩,⟨(R u107 Z2217 107),(R Z6597 u64 64),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3038 121),(R (R Z7793 u46 46) u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4552,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1546 78),(R Z5777 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z7008 u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3337⟩,⟨⟨(R Z964 u87 87),(R (R Z4971 u15 15) u79 79),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u107 Z1799 107),(R Z6098 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u53 Z2725 53),(R Z7443 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5167,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2010,(R Z6446 u64 64),Z2010,Z2010⟩,⟨Z2908,Z7680,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),Z4175,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5576,Z1386,Z1386⟩,⟨(R u107 Z2237 107),Z6662,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7836 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4644,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5833,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2585,Z7079,Z2585,Z2585⟩,Z3384⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z7474,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31638 ok31638)
