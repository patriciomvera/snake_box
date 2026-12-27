import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359011) (lf 972881985733853246) (lf 90117)) (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 12027664485213765386246) (lf 8486529212276024311894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404901) (lf 7674566187574735667212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1253521) (lf 3490133) (lf 140752388325470) (lf 1253521)) (node (lf 15906250917) (lf 9371927873127721943092) (lf 15906250917) (lf 15906250917)) (node (lf 1728595) (lf 1022424877082640398) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 846759203250028564) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9372026953419035902006) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384969) (lf 1022439171941974048) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 846773497304055834) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 622597) (lf 12550627475) (lf 12550627475)) (node (lf 1126004373065261234) (lf 1035953265466703948) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890961569) (lf 118759873077336) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304358756543) (lf 936852087592583204) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1138823) (lf 3244337) (lf 999917877149286488) (lf 1138823)) (node (lf 10773348927599102173188) (lf 1144039658738401380) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5973286983) (lf 8855464099248444571744) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 1153025967607234572) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 3162463) (lf 13624369291) (lf 13624369291)) (node (lf 16040583345) (lf 8264979114614571089974) (lf 16040583345) (lf 16040583345)) (node (lf 64327135043605) (lf 1022424877485293588) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 855787293226024980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10256632912558071889926) (lf 98965106884660) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 138550948364346) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 140752723410980) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248985305) (lf 140752253567002) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832378005) (lf 688133) (lf 14832378005) (lf 14832378005)) (node (lf 8523341883) (lf 126458199326806) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 1044959920871243838) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 1153035864956862502) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3522875) (lf 999920076306759742) (lf 1155205)) (node (lf 15503532199) (lf 819754093865517108) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 15235252347) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 990874390923231246) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3211625) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 123157516910646) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1022425977131155478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 6789122477532624715798) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 837769595309211702) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 9371927876426256826426) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 103365904982064) (lf 69825498701911) (lf 69825498701911)) (node (lf 1024123) (lf 936852087324147744) (lf 1024123) (lf 1024123))) (node (node (lf 12819112091) (lf 15436144742) (lf 12819112091) (lf 12819112091)) (node (lf 3825606689) (lf 138553766936676) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 140754334302278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 1153025970023153712) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204805) (lf 3211591) (lf 999920076843630662) (lf 204805)) (node (lf 11342766245) (lf 1144013269854945332) (lf 11342766245) (lf 11342766245)) (node (lf 62127843418185) (lf 1022431474018287628) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 140750105985038) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 8855401025763917086774) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1022435873004388378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564565) (lf 120958896750614) (lf 7852564565) (lf 7852564565))) (node (node (lf 7969822190145161576596) (lf 102263507484730) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639157) (lf 15435874380) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 1022424879901212728) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224653501) (lf 990910676015448096) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966841495) (lf 139646433132551) (lf 14966841495) (lf 14966841495)) (node (lf 8338874188302428700867) (lf 1080989262411497556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 17181925596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 936852088934760504) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3227941) (lf 936856487249707076) (lf 548871)) (node (lf 3422904355) (lf 1080987064931844192) (lf 3422904355) (lf 3422904355)) (node (lf 118210990497987) (lf 9371981935014948159574) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404873) (lf 1153011673955860492) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1646745) (lf 3178841) (lf 1646745) (lf 1646745)) (node (lf 12684927117) (lf 9298167918430513791028) (lf 12684927117) (lf 12684927117)) (node (lf 6107586627) (lf 124809334865934) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 1153006176934510612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 981886979388571706) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905540248) (lf 1022408385884373028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 936852086921494554) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797013) (lf 117656804573260) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078618) (lf 1144040757645852748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345441489) (lf 122058407960670) (lf 141302345441489) (lf 141302345441489)) (node (lf 9408965512754617893054) (lf 1044956070835716132) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3473717) (lf 127558114312296) (lf 1204363)) (node (lf 12148088997) (lf 1144040758115811430) (lf 12148088997) (lf 12148088997)) (node (lf 7047028805) (lf 9371981940512506298464) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 1153029266142167052) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635831462) (lf 9371783759039157452854) (lf 130854635831462) (lf 130854635831462)) (node (lf 12544308434414017740820) (lf 1044959918052671508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958563) (lf 999902481302142996) (lf 958563) (lf 958563))) (node (node (lf 12282175639) (lf 981883683873701940) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 1008908577555513402) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 103365233893414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16443449529) (lf 990882088712699936) (lf 16443449529) (lf 16443449529))) (node (node (lf 12684796045) (lf 14362386518) (lf 12684796045) (lf 12684796045)) (node (lf 12819325111) (lf 123159932829786) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 1022435875822960708) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 7674674293757002055728) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3473729) (lf 990900782826569796) (lf 1105927)) (node (lf 8486322021408760414342) (lf 8855256909476329340980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 7674566188674247294990) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 138550679928886) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 1022439171270885398) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 7231862349700968775702) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 12214919222) (lf 3825475609) (lf 3825475609)) (node (lf 9076626847213796245654) (lf 9371954898024021098554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 1022425978875985968) (lf 15101321435) (lf 15101321435)) (node (lf 2072827) (lf 140750106132512) (lf 2072827) (lf 2072827))) (node (node (lf 14966595735) (lf 16912523388) (lf 14966595735) (lf 14966595735)) (node (lf 1441185969377509408) (lf 139653412798566) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 1044959922079203408) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 8560181059691454447664) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335897) (lf 3342663) (lf 990910679236673616) (lf 335897)) (node (lf 11879653541) (lf 131953475846196) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 1044959917515800588) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1153029266276384782) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 8486484158687564480566) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1022407286104293408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 1153025968278323222) (lf 2007269) (lf 2007269))) (node (node (lf 1270046982567772170) (lf 963872580610506757) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622745) (lf 125351037141068) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401054597152) (lf 124809335210040) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445872513900345000124) (lf 140752253616160) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619568790) (lf 1026938371845161046) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55531042021443) (lf 1144046255204073556) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 140754334580840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293463) (lf 990896383974686776) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 140750643232836) (lf 286739)) (node (lf 12013854883) (lf 1144037459110920199) (lf 12013854883) (lf 12013854883)) (node (lf 963880284776317062) (lf 9371954915616207143002) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 1153018271025725452) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 129754989985956) (lf 9298194940028278063156) (lf 129754989985956) (lf 129754989985956)) (node (lf 14430134419) (lf 1022405086275698708) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 990879888884105236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981044251920580612) (lf 8926167047) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 1144016568389828666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844703002650) (lf 124807187562532) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781943) (lf 990899680496353306) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094669) (lf 126452763508812) (lf 10403094669) (lf 10403094669)) (node (lf 1548475) (lf 14630469716) (lf 1548475) (lf 1548475)) (node (lf 8302034753247350751392) (lf 17181409379) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304358904033) (lf 8560081975002093977638) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597587) (lf 3178809) (lf 140753059151976) (lf 1597587)) (node (lf 1368103) (lf 1144046255204073477) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9371981942711529554020) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 990910674673270796) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187981) (lf 3375461) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 981884780365316150) (lf 1450033) (lf 1450033)) (node (lf 65427317923927) (lf 1022405086409916438) (lf 65427317923927) (lf 65427317923927)) (node (lf 974931) (lf 990899680093700116) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 1026919680147488820) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 8043744288718243676218) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1022425978204897318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 15638143161) (lf 990888685782564896) (lf 15638143161) (lf 15638143161))) (node (node (lf 846764701211852940) (lf 15033171973) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325179) (lf 138553095848026) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 140752723673156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 1153022671488221232) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3490115) (lf 990910678431367236) (lf 581639)) (node (lf 3825541159) (lf 8264979113515059462196) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1022408384273760268) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1153012773601722382) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 3375473) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 1026920777310175286) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 1022405086678351898) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 846773497035620374) (lf 1859795) (lf 1859795))) (node (node (lf 10805780631) (lf 1035927978779656246) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 9371981919621785370682) (lf 3825655861) (lf 3825655861)) (node (lf 14967070935) (lf 1044959919931719728) (lf 14967070935) (lf 14967070935)) (node (lf 2072701) (lf 1153029267484344352) (lf 2072701) (lf 2072701))) (node (node (lf 10403111055) (lf 17046757502) (lf 10403111055) (lf 10403111055)) (node (lf 5570617411) (lf 1026938369496236116) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 1022439175700070488) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293455) (lf 1153040263674527792) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3178833) (lf 1044956073788506192) (lf 1187975)) (node (lf 15637815465) (lf 1026919677798547508) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353737) (lf 1022399588314824718) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089199) (lf 8191327224318187470862) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 8412724203990356328502) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348761) (lf 103364831240224) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 1153035863883120662) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 1080966174076698682) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 1144031961552699468) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 104466221916222) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093884496544902529118) (lf 7674638258362913259556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 8486484176279750525014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 5903624713299868942348) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244315) (lf 8191291218610912624696) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 120960239239248) (lf 1138821)) (node (lf 55528894308389) (lf 1080989263820882020) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 9298194960918998990938) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855486620552901755048) (lf 936852085981970444) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885902347) (lf 3440987) (lf 2885902347) (lf 2885902347)) (node (lf 12819243175) (lf 102266795671606) (lf 12819243175) (lf 12819243175)) (node (lf 48933972369477) (lf 1022418280415428628) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419117745) (lf 7674638249566820237332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925139) (lf 819754097288069172) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796951) (lf 123157785346106) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350219) (lf 1022431475628900388) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249001657) (lf 8560226083593100328986) (lf 17249001657) (lf 17249001657))) (node (node (lf 14832328845) (lf 139646433067013) (lf 14832328845) (lf 14832328845)) (node (lf 16980091061) (lf 17046683732) (lf 16980091061) (lf 16980091061)) (node (lf 9445746396616225063072) (lf 1022424880303865918) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 1157564759124345056) (lf 120958896881702) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 106501) (lf 3359035) (lf 990906279982137406) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1144052852743716988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 9372026979807314968678) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 990873291411587086) (lf 1941707) (lf 1941707))) (node (node (lf 1187983) (lf 3506533) (lf 1187983) (lf 1187983)) (node (lf 1450153) (lf 1144014369366573110) (lf 1450153) (lf 1450153)) (node (lf 65427317907527) (lf 1022418280549646358) (lf 65427317907527) (lf 65427317907527)) (node (lf 679987) (lf 140752253517844) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 1135006071070359604) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 9371909862027747311674) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 1044959919260631078) (lf 138553499295962) (lf 138553499295962)) (node (lf 1108019664322756792) (lf 990893083829141536) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990895282450497676) (lf 15301910628) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 2089151) (lf 131956428636256) (lf 2089151) (lf 2089151)) (node (lf 130307766132933) (lf 124809335324742) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293449) (lf 120958896963632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3260741) (lf 1153049061109858372) (lf 1630343)) (node (lf 7046766629) (lf 12080218164) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 124807187365900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 1153022669206519822) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940559) (lf 3482023) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 8043744286519220420662) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 124807187480602) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 990893083158052886) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 1144014369366392837) (lf 14563877013) (lf 14563877013)) (node (lf 3825639465) (lf 14362001484) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 140754334122032) (lf 1843297) (lf 1843297)) (node (lf 208915598884972) (lf 1153030366995988512) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14966546575) (lf 131950455947348) (lf 14966546575) (lf 14966546575)) (node (lf 14161584323) (lf 1144034160575987796) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 124809469722718) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227925) (lf 1153043562209460272) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3342673) (lf 999920078051590232) (lf 1187973)) (node (lf 3959775243) (lf 9371909858729212428340) (lf 3959775243) (lf 3959775243)) (node (lf 131955422724240) (lf 1022413881966198798) (lf 131955422724240) (lf 131955422724240)) (node (lf 13577312605488510992464) (lf 1153043559927758862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 8486529194683838267446) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691760790363645214744) (lf 1022425977802244128) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800631) (lf 140752253534230) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 1144016568389681157) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 1026943867054456908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345490641) (lf 108864268427334) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457101795695841518534718) (lf 7231952429390097743908) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1319065) (lf 1135026961187028999) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 8412724221582542372950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 846759202713157644) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211553) (lf 8560289150480558047288) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3457315) (lf 120959031279678) (lf 548869)) (node (lf 15100813465) (lf 1026943867054456839) (lf 15100813465) (lf 15100813465)) (node (lf 12027736542807803314182) (lf 9298185951520720978006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257893) (lf 990879888347234316) (lf 15638257893) (lf 15638257893))) (node (node (lf 1384593) (lf 3539285) (lf 140753059414120) (lf 1384593)) (node (lf 12685025421) (lf 8412724202890844700724) (lf 12685025421) (lf 12685025421)) (node (lf 5839167571) (lf 1022425976594284558) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 7969669061156398088212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9372080996614564446262) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 1044959918857977888) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 7674638252865355120666) (lf 2023655) (lf 2023655))) (node (node (lf 14698111123) (lf 1089612) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1080989262411497548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474257) (lf 124809066807384) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106334) (lf 120958896865316) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204359) (lf 3309873) (lf 1044953873423073368) (lf 1204359)) (node (lf 12148056227) (lf 1080990363332509798) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 9298185957018279116896) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 7674728317161321299980) (lf 909411) (lf 909411))) (node (node (lf 909811796654784651) (lf 3244383) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16040468623) (lf 8412553067204515938358) (lf 16040468623) (lf 16040468623)) (node (lf 12544308436063486623812) (lf 1022431474555158548) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445818464106941382832) (lf 936852086518841364) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10256777027746147745798) (lf 963869282075574277) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 65424633159703) (lf 139650460008506) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 140754334023716) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985273) (lf 1153043560733065242) (lf 17248985273) (lf 17248985273))) (node (node (lf 12684894349) (lf 1089620) (lf 12684894349) (lf 12684894349)) (node (lf 8523341879) (lf 131955757547606) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 140752723623998) (lf 811043) (lf 811043)) (node (lf 3260675) (lf 999920074696146982) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3350935) (lf 140752253861950) (lf 1220741)) (node (lf 12282290339) (lf 8264961099116549947444) (lf 12282290339) (lf 12282290339)) (node (lf 15638143177) (lf 124809066274904) (lf 15638143177) (lf 15638143177)) (node (lf 1126030764565872842) (lf 1153003977508569102) (lf 1126030764565872842) (lf 1126030764565872842))) (node (node (lf 3288473615) (lf 3228009) (lf 3288473615) (lf 3288473615)) (node (lf 16174686377) (lf 125356540198966) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 1022431474689376278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 7969714098252183502870) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 100064618446902) (lf 2214797333) (lf 2214797333)) (node (lf 7010591510958326464662) (lf 8412724206189379584058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 124807187660848) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 972880884343177248) (lf 1040507) (lf 1040507))) (node (node (lf 14966595739) (lf 16107217008) (lf 14966595739) (lf 14966595739)) (node (lf 175926021652528) (lf 139653278580836) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 1022435876628267088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 990899681972748336) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3227975) (lf 1044956073117417542) (lf 204817)) (node (lf 11879653543) (lf 119858847760436) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192781) (lf 1022435872064864268) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 7674701296663068655630) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 3473779) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 9371909859828724056118) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 124809334964250) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 999902481436360726) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 16107044940) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457315920) (lf 1022425979412856888) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224522429) (lf 1153040262600785952) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14966841487) (lf 139647037456468) (lf 14966841487) (lf 14966841487)) (node (lf 1613893) (lf 1144039658134208596) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 140752723886174) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 120958897029176) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 972885284268736580) (lf 155659)) (node (lf 87650737709102135901454371) (lf 1135030260460388448) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007083520195) (lf 9372026971011221946454) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257865) (lf 7231916387398939181068) (lf 15638257865) (lf 15638257865))) (node (node (lf 1646761) (lf 3211609) (lf 1646761) (lf 1646761)) (node (lf 15906349221) (lf 9371954894725486215220) (lf 15906349221) (lf 15906349221)) (node (lf 6107586579) (lf 1044959917650018318) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 6789122476433113088020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (node (lf 6936804533563976614036) (lf 1008908577555447866) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 1022413883442593828) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 120958896783386) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797005) (lf 119855827861580) (lf 10805797005) (lf 10805797005)) (node (lf 12685107381) (lf 1144046255204073548) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 124809469460574) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067261) (lf 140752253648932) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335435) (lf 3522869) (lf 17181671612) (lf 1335435)) (node (lf 15369314469) (lf 1144040758250029158) (lf 15369314469) (lf 15369314469)) (node (lf 5973352521) (lf 9298240000213807661152) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1153030365653811212) (lf 811083) (lf 811083))) (node (node (lf 1207006482650996740) (lf 3408225) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 130853696225422) (lf 12214435894) (lf 130853696225422) (lf 130853696225422)) (node (lf 12544308436063486509076) (lf 140752723279892) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958547) (lf 140750106034196) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 1008905281637974068) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730988573316399126) (lf 1026922976333430842) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 124807187578918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248887001) (lf 7305658338692754096160) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832279693) (lf 14362402902) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866551) (lf 125358956118106) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 124809335308356) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 990893084902883376) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3522881) (lf 8560181070686570725444) (lf 122887)) (node (lf 1384489) (lf 9297978767246163886132) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 990879888481452046) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 3359083) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 139650191573046) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 1044959918186889238) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 990882088041611286) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 981884783385329718) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651826838) (lf 8855464078357723643962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 1022431476434206768) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089211) (lf 990896382364074016) (lf 2089211) (lf 2089211))) (node (node (lf 12819112079) (lf 16912539772) (lf 12819112079) (lf 12819112079)) (node (lf 175925618933792) (lf 138554572243056) (lf 175925618933792) (lf 175925618933792)) (node (lf 65428391796839) (lf 140752723771472) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211535) (lf 1153030368069730352) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598041) (lf 3375437) (lf 8191327260602071187536) (lf 598041)) (node (lf 12416524453) (lf 138550545711156) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192721) (lf 140752723214348) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974511) (lf 1153030365788028942) (lf 1974511) (lf 1974511))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 8855419040162426601526) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1022408385615937568) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 990899680227917846) (lf 2007221) (lf 2007221))) (node (node (lf 1270064574753816586) (lf 981886979388424197) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 833265998702641304) (lf 138546787287116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025212121) (lf 1044959920468590648) (lf 123710025212121) (lf 123710025212121)) (node (lf 9445872513899808129212) (lf 1153043561135718432) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581619568782) (lf 1135024762902249558) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 46734412161093) (lf 1144052852273938516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 5903597691702104670220) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 8560145035292481929272) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 120959568150598) (lf 548883)) (node (lf 1017911383462019235) (lf 1144037459715145824) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1035937878814244998) (lf 8486529214475047567450) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241449) (lf 7231952416195958210572) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 129754184581260) (lf 9371981916323250487348) (lf 129754184581260) (lf 129754184581260)) (node (lf 14698569923) (lf 1022407285298987028) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314385) (lf 1153009475469443092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83418980840614172431630340) (lf 119855827861509) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 12482936890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696389844702937114) (lf 1022421580024102948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577650871) (lf 1153029267081691162) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684845205) (lf 131950321729612) (lf 12684845205) (lf 12684845205)) (node (lf 16980091067) (lf 15033172052) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 17181728956) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 1153018272770555942) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597603) (lf 3211577) (lf 990899682912272446) (lf 1597603)) (node (lf 56628540153895) (lf 1144046255673950320) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 9298240002412830916708) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153040261258608652) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 3391845) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 1008906378532192310) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 1022407285433204758) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1153029266679037972) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 1035926879268028468) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 8265105217603160948794) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1022431475763118118) (lf 15101305051) (lf 15101305051)) (node (lf 1153056760913527000) (lf 1153018272367902752) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 990879889287708812) (lf 15033475168) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564855) (lf 139652607492186) (lf 1564855) (lf 1564855)) (node (lf 107598678076773038304280644) (lf 140754334285892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 855787295105073200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3178821) (lf 999920076709412932) (lf 1171591)) (node (lf 7046766631) (lf 8412553066105004310580) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1022413881831981068) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177957) (lf 7674638246268285353998) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 3408241) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 1035927976699134006) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 1022413882771505178) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 990888685111476246) (lf 1859763) (lf 1859763))) (node (node (lf 12416393367) (lf 1035927978913873974) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 9372026955618059157562) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114587355) (lf 140749300326448) (lf 17114587355) (lf 17114587355)) (node (lf 1711436586065756268) (lf 7674737335355692335136) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819062935) (lf 117656804573268) (lf 12819062935) (lf 12819062935)) (node (lf 97322144410151951708749891) (lf 1135024762163740756) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798918) (lf 1044959922616074328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326223) (lf 999920075367235632) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3211601) (lf 140752254009424) (lf 1253511)) (node (lf 15637881001) (lf 1135006070466052148) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353681) (lf 1022405085873045518) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 1153040261392826382) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 3391869) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447603) (lf 8855446061760190873654) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287332425) (lf 124807187529760) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1080966174210916410) (lf 1269899) (lf 1269899)) (node (lf 32439015923739) (lf 1008926169741606988) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179345) (lf 124807321976894) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902529086) (lf 990888686051000356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830169) (lf 1080983766262743130) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115941660810297348) (lf 8855419057754612645974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 7231790286609372577804) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277083) (lf 1153035866164822072) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 999913479102775376) (lf 1204357)) (node (lf 10773132748219717271556) (lf 1135032459349426276) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 9371981937213971415130) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 999902480765272076) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 11879637135) (lf 837769591886659638) (lf 11879637135) (lf 11879637135)) (node (lf 46734814781461) (lf 103364025933844) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107210014928) (lf 1153018271562596372) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147957909) (lf 98965106819124) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930791) (lf 125356808634426) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 1022435873675477028) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577798361) (lf 1153035864151556122) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832607387) (lf 139646903238732) (lf 14832607387) (lf 14832607387)) (node (lf 2072765) (lf 119861129461846) (lf 2072765) (lf 2072765)) (node (lf 1859683) (lf 1022425979815510078) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 1044938478783889446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3391803) (lf 1153035866567475262) (lf 172037)) (node (lf 10847144912192706764806) (lf 1144052852273938439) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14564270277) (lf 9372081023002843512934) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 1153002877996924942) (lf 1958115) (lf 1958115))) (node (node (lf 1171595) (lf 3424615) (lf 1171595) (lf 1171595)) (node (lf 1450129) (lf 12214501430) (lf 1450129) (lf 1450129)) (node (lf 52232641372183) (lf 103364160151574) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 1153049057888632852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669463) (lf 8265123232001670463546) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 140752723427366) (lf 1826911) (lf 1826911)) (node (lf 1153056760108089528) (lf 1153022670414479392) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 990895282853150860) (lf 15301927012) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228325425) (lf 138553498501216) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 1022439174492110918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 999902483181191216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3293509) (lf 8560226107782356140102) (lf 139271)) (node (lf 3825606697) (lf 981883680853688372) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1022421578413490188) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941733) (lf 882808890587643918) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 3506545) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 8265105215404137693238) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 1022421579353014298) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 855787293360242710) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 1144014369836744758) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 14630469708) (lf 3825639449) (lf 3825639449)) (node (lf 53332690018385) (lf 103366441852984) (lf 53332690018385) (lf 53332690018385)) (node (lf 1711436586065756268) (lf 7969930276531855818784) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966841499) (lf 138547525812308) (lf 14966841499) (lf 14966841499)) (node (lf 13624729795) (lf 1135030259721961556) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 127558584336488) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 1153049059767681072) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3375445) (lf 1044956074325377112) (lf 1253509)) (node (lf 1342104577679573002) (lf 8265123228703135580212) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 131956429430928) (lf 1022418280012775438) (lf 131956429430928) (lf 131956429430928)) (node (lf 13577312605488510992432) (lf 1153049057485979662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 9371972910223507357750) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691792317210438467608) (lf 1022431475360464928) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 1153049058022850582) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 1080987063388209228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345490593) (lf 124807858847814) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358953183) (lf 990893084097576996) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1319057) (lf 1135026961925505114) (lf 1319057) (lf 1319057)) (node (lf 125357547602052) (lf 8486511197877514797142) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282128667113555558440) (lf 990874390789013516) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244321) (lf 1153043562746331192) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 999903583498125374) (lf 90119)) (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 9371972927815693402198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659625) (lf 1153009474932572172) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1646737) (lf 3408215) (lf 1153049062854688862) (lf 1646737)) (node (lf 15906349233) (lf 8486511179185817124916) (lf 15906349233) (lf 15906349233)) (node (lf 6107603027) (lf 1022431474152505358) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363537) (lf 1153003977911222292) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 12482871354) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 140752723378208) (lf 15101272265) (lf 15101272265)) (node (lf 2023639) (lf 1153018271965249562) (lf 2023639) (lf 2023639))) (node (node (lf 14698111115) (lf 1105996) (lf 14698111115) (lf 14698111115)) (node (lf 1126004373065261210) (lf 1135032458745249868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123709890896033) (lf 14765490275) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445881521099734106302) (lf 140750106165284) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335431) (lf 3375413) (lf 140751985410136) (lf 1335431)) (node (lf 15369281699) (lf 1135033558861054054) (lf 15369281699) (lf 15369281699)) (node (lf 5436416069) (lf 9371972933313251541088) (lf 5436416069) (lf 5436416069)) (node (lf 1007727) (lf 990899679556829196) (lf 1007727) (lf 1007727))) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 8855274924974350483510) (lf 12819161231) (lf 12819161231)) (node (lf 12544182333624451366932) (lf 1022435872601735188) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445818463007429755056) (lf 972880883537870868) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84023517546404981246148614) (lf 963869285364187188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 963872580610719802) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610245001371) (lf 1022413883576811558) (lf 122610245001371) (lf 122610245001371)) (node (lf 16443580633) (lf 1153049058291286042) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832377997) (lf 1106004) (lf 14832377997) (lf 14832377997)) (node (lf 69823216705591) (lf 138552827412566) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 1022425980218163268) (lf 1876195) (lf 1876195)) (node (lf 3293443) (lf 140752253665318) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3375425) (lf 1153043563148984382) (lf 1351813)) (node (lf 15503515811) (lf 8412535051706494795828) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 1022395190134030348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1153006176531857422) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 3260777) (lf 5435957263) (lf 5435957263)) (node (lf 16174686353) (lf 126456051843126) (lf 16174686353) (lf 16174686353)) (node (lf 122610110882003) (lf 1022435872735952918) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 990879889018322966) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 12214902838) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 8855446063959214129210) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576329145255452758) (lf 1022421580829409328) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1007707) (lf 120958896832544) (lf 1007707) (lf 1007707))) (node (node (lf 10805764239) (lf 16107233392) (lf 10805764239) (lf 10805764239)) (node (lf 175926021652512) (lf 131956831289446) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003056068993060733092) (lf 124809335406672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293453) (lf 1153029268558086192) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3260743) (lf 140752253927494) (lf 335889)) (node (lf 12416524455) (lf 123157382692916) (lf 12416524455) (lf 12416524455)) (node (lf 53331750395921) (lf 124809334849548) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735143) (lf 990896381156114446) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 8265123229802647207990) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076770979996205891734) (lf 1044959918455324698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852433461) (lf 140750106050582) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 16912449612) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315872) (lf 1022431476971077688) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9445872513900345131228) (lf 999920074293493792) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771900466610318) (lf 981902372551442437) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 46734412128323) (lf 1135033558256894036) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266394278) (lf 140754334498910) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227927) (lf 1044938479991849016) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3309861) (lf 120959433932868) (lf 286731)) (node (lf 11208532131) (lf 1144037459110920197) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 8412724223781565628506) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 7674638245168773726220) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15906152589) (lf 8486529193584326639668) (lf 15906152589) (lf 15906152589)) (node (lf 14698602707) (lf 140752723230734) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 7674566191972782178324) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801155093) (lf 98965106622469) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1026922976333365306) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 1022418281489170468) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783927) (lf 140750106083354) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894363) (lf 123154362794060) (lf 12684894363) (lf 12684894363)) (node (lf 12685107381) (lf 1144052852273938508) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 127555966140515) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067249) (lf 6789194543922755797030) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597579) (lf 3408183) (lf 1044957171957956702) (lf 1597579)) (node (lf 15369412773) (lf 1135039056419192944) (lf 15369412773) (lf 15369412773)) (node (lf 7047094345) (lf 9372026976508780085344) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 990906276626694156) (lf 811051) (lf 811051))) (node (node (lf 9731940491) (lf 3490145) (lf 9731940491) (lf 9731940491)) (node (lf 130854635831438) (lf 100061195894838) (lf 130854635831438) (lf 130854635831438)) (node (lf 1761367) (lf 140754333892628) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 990896381558767636) (lf 958515) (lf 958515))) (node (node (lf 118209782161559) (lf 1026919680013271092) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091763) (lf 1135009369000935482) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 1022421580158320678) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248886969) (lf 846773497706709024) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832607381) (lf 14630821978) (lf 14832607381) (lf 14832607381)) (node (lf 1564859) (lf 126458467762266) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1022439174357893188) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8191183127821809025072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3547567) (lf 990906280384790596) (lf 188423)) (node (lf 2751782949) (lf 9371765743541136310324) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 1022405085738827788) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 1153009475066789902) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 963870381587464246) (lf 3557187619) (lf 3557187619)) (node (lf 135804653084887) (lf 140752723296278) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 1008906381149601846) (lf 5973155865) (lf 5973155865)) (node (lf 9076653868811560468630) (lf 9298185936127558189114) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 1022435874480783408) (lf 15101321431) (lf 15101321431)) (node (lf 2056411) (lf 1153025968949411872) (lf 2056411) (lf 2056411))) (node (node (lf 14966595727) (lf 17046741118) (lf 14966595727) (lf 14966595727)) (node (lf 1597507) (lf 139654083887216) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 140754334384208) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244303) (lf 990906279042613296) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598057) (lf 3457357) (lf 1153040265822011472) (lf 598057)) (node (lf 15637749925) (lf 139650057355316) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632368042000) (lf 140754333827084) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 990906276760911886) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530148) (lf 9298140897932261146678) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348821) (lf 1022413883174158368) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 990900779739562006) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270064576834265106) (lf 981886982408585274) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1531963) (lf 139646433132620) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 140752723574840) (lf 123710025212113) (lf 123710025212113)) (node (lf 9335178535360133824700) (lf 1153049058693939232) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581619536014) (lf 1144031962157006934) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 55531042086981) (lf 8265123247394833252438) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7674485122781442850828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162395) (lf 1153025970560024632) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3227943) (lf 140750777450566) (lf 548899)) (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9298185953719744233562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 1153022669072302092) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 129754989985932) (lf 9372026952319524274228) (lf 129754989985932) (lf 129754989985932)) (node (lf 14698569875) (lf 1022408384810631188) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 7231862348601457147924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10182981059645284720644) (lf 139646903238663) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 117660227125306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388194831515674) (lf 1022424878559035428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249001705) (lf 7674737332057157451802) (lf 17249001705) (lf 17249001705))) (node (node (lf 14832328853) (lf 138547391594572) (lf 14832328853) (lf 14832328853)) (node (lf 1548469) (lf 16107044948) (lf 1548469) (lf 1548469)) (node (lf 9445746397716005126304) (lf 17181409403) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 8560118003799113007142) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 990900782423916606) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 1144046255204073479) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270279) (lf 9372026978707803340900) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 140752253452300) (lf 1941731) (lf 1941731))) (node (node (lf 1215980696489771014) (lf 3424613) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 7583703057) (lf 1035927976699068470) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 1022408384944848918) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 990906277163565076) (lf 811091) (lf 811091))) (node (node (lf 14429905047) (lf 1080962875541815348) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091735) (lf 8412679170193105797178) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 1022435873809694758) (lf 16980353243) (lf 16980353243)) (node (lf 1153056760913526968) (lf 846777895753285664) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990895282853200020) (lf 15033171975) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114325175) (lf 125359358771296) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280612) (lf 1022431477910601798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 936852088397889584) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3195205) (lf 1044956072983199812) (lf 1237127)) (node (lf 3288670245) (lf 9297996781644673400884) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1022418279878557708) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980517101) (lf 990888684574605326) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715087) (lf 3441009) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 1080963973643927606) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 1022418280818081818) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1153018271696814102) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 1080963975053443126) (lf 14563877015) (lf 14563877015)) (node (lf 3825655849) (lf 9372080998813587701818) (lf 3825655849) (lf 3825655849)) (node (lf 17114587351) (lf 140752723509296) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065756268) (lf 7969885240535582031904) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966546583) (lf 123154362794068) (lf 14966546583) (lf 14966546583)) (node (lf 13356277955) (lf 1144031961552699476) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 140752723837016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 1044956071641022512) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3244369) (lf 1153043564356943952) (lf 1384583)) (node (lf 8560118009301034123428) (lf 1144013269855010868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131956429430984) (lf 1022407284896333838) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913489) (lf 999920073085534222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570256915) (lf 3416479) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740197) (lf 9298167919530025418806) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 1022421579755667488) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 999920073622405142) (lf 8523800679) (lf 8523800679))) (node (node (lf 1532059) (lf 1135009369605242938) (lf 1532059) (lf 1532059)) (node (lf 11585104751532957909034) (lf 1026940568519524428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345490649) (lf 107764756799556) (lf 141302345490649) (lf 141302345490649)) (node (lf 14093884496544902398014) (lf 8560081973902582349860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830161) (lf 1080983766396960858) (lf 6509830161) (lf 6509830161)) (node (lf 109964384813188) (lf 9298140915524447191126) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243881) (lf 7674512144379207122956) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293467) (lf 1044956072177893432) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 140751448539216) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1144039658604183652) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 9372026973210245202010) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 140750105968652) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 16040468647) (lf 7896044233139708969014) (lf 16040468647) (lf 16040468647)) (node (lf 64327403610181) (lf 124807187431444) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464107210014896) (lf 990893083023835156) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810731505810817156) (lf 12080701492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 126456320278586) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 124809335046180) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577667257) (lf 8191327230915257237530) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805747853) (lf 139646433067015) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1022431477373730878) (lf 827491) (lf 827491)) (node (lf 3187075) (lf 140750106181670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 303109) (lf 3440955) (lf 990910678028714046) (lf 303109)) (node (lf 10847144912192639614982) (lf 1144052852877934716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 5903633721598635327502) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (node (lf 1974449) (lf 117659958689846) (lf 1974449) (lf 1974449)) (node (lf 65427317907479) (lf 124807187447830) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023669) (lf 846761402407534614) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 1144013269854748679) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 8412697184591615311930) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 140754334040102) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153055660596461752) (lf 855787294031331360) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10805797015) (lf 15435874309) (lf 10805797015) (lf 10805797015)) (node (lf 4228325409) (lf 139653010145376) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 1044959921408114758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 140750106263600) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3342661) (lf 1153035867104346182) (lf 204807)) (node (lf 7046832169) (lf 1008905279020564532) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531337228) (lf 1022424876948422668) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2072813) (lf 936852086116188174) (lf 2072813) (lf 2072813))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8412679167994082541622) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 1022424877887946778) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 936852086653059094) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563942553) (lf 1144014369366392839) (lf 14563942553) (lf 14563942553)) (node (lf 11511025036863824265240) (lf 15033172044) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018337) (lf 124807187726392) (lf 53332690018337) (lf 53332690018337)) (node (lf 208915598835820) (lf 990906277968871456) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12819030159) (lf 139646433132549) (lf 12819030159) (lf 12819030159)) (node (lf 14161600707) (lf 1144037459110920276) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 17181671523) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 855787295641944120) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3424597) (lf 140752254074968) (lf 1384581)) (node (lf 12685025445) (lf 8412697181293080428596) (lf 12685025445) (lf 12685025445)) (node (lf 1080987069898621072) (lf 103363623280654) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510795824) (lf 5903633724897170210836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 3539325) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 9298194941127789690934) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210304249880) (lf 1022435873407041568) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798647) (lf 1153009475872096282) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 1144016568389681159) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 1135030259721961548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890961617) (lf 114361826566224) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358887647) (lf 8560118002699601379364) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1843361) (lf 1144034160575987717) (lf 1843361) (lf 1843361)) (node (lf 125357748953220) (lf 9298167937122211463254) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282160193960348811304) (lf 1153003977374351372) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277089) (lf 882809993186279486) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 140750240579646) (lf 155655)) (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504451858438) (lf 9298194958719975735382) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16175145191) (lf 7231862344203410636812) (lf 16175145191) (lf 16175145191))) (node (node (lf 1384601) (lf 3424599) (lf 1384601) (lf 1384601)) (node (lf 15906250893) (lf 8855446060660679245876) (lf 15906250893) (lf 15906250893)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 846761402273316884) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 102260219150394) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272217) (lf 140754333990944) (lf 15101272217) (lf 15101272217)) (node (lf 2023607) (lf 855787293628678170) (lf 2023607) (lf 2023607))) (node (node (lf 14698373275) (lf 9060384844) (lf 14698373275) (lf 14698373275)) (node (lf 1126003273486450842) (lf 1144039658134208588) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345474209) (lf 15235514556) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099733975230) (lf 1153035864822644772) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597575) (lf 3424565) (lf 122060556173406) (lf 1597575)) (node (lf 125906229436579) (lf 1135033558995271782) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 9298194964217533874272) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 8560172032700990390284) (lf 909387) (lf 909387))) (node (node (lf 1206973497100812292) (lf 3318163) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 104465417158798) (lf 9297996782744185028662) (lf 104465417158798) (lf 104465417158798)) (node (lf 12544308436063486623764) (lf 124809334915092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974965) (lf 120958896734228) (lf 974965) (lf 974965))) (node (node (lf 10256777044238889312262) (lf 981883680853491717) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104730989123407855654) (lf 981886979388637242) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 1022418281623388198) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443580601) (lf 6493992592248802672672) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832607393) (lf 14362001413) (lf 14832607393) (lf 14832607393)) (node (lf 12819325111) (lf 139652339056726) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 1022431477776384068) (lf 1892579) (lf 1892579)) (node (lf 3326211) (lf 846777896827027504) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3408193) (lf 7674737355146901635140) (lf 1613957)) (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1022398488668962828) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 6493974567954688507918) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 3309929) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 124809334931478) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 1153009475603660822) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 12214255623) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 9298167921729048674362) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 1022424879364341808) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007675) (lf 999902482107449376) (lf 1007675) (lf 1007675))) (node (node (lf 12819112087) (lf 16912449541) (lf 12819112087) (lf 12819112087)) (node (lf 175926021586976) (lf 138553901154406) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 1022439175163199568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 990900781484392496) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3293511) (lf 1153049061244076102) (lf 598033)) (node (lf 15637749927) (lf 125356405981236) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418129) (lf 1022439170599796748) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 1153025967741452302) (lf 16175194343) (lf 16175194343))) (node (node (lf 7674638256168252850316) (lf 3539315) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 8412697182392592056374) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 140752723329050) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 990896381692985366) (lf 2072821) (lf 2072821))) (node (node (lf 50031738707979) (lf 102263641767994) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 17046683724) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457250336) (lf 1022435875017654328) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9445872513900345131196) (lf 1044956070567280672) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999887088542466190) (lf 1008923970718318597) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 55530505150531) (lf 1144040757645852756) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 140753059471464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 140750106329144) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 999906882033008708) (lf 548875)) (node (lf 12013838499) (lf 1144037459580928096) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 9298167939321234718810) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145189) (lf 990888684440387596) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 103365905514636) (lf 9371972909123995729972) (lf 103365905514636) (lf 103365905514636)) (node (lf 14430134467) (lf 140754333843470) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347121) (lf 7969714097152671875092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182836929063844724740) (lf 100064618266629) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 1080966172667117626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844703002698) (lf 103365099675684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781975) (lf 990896381961420826) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378011) (lf 125353251864652) (lf 14832378011) (lf 14832378011)) (node (lf 139100906021045) (lf 14362001492) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 127558584074344) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249067233) (lf 990888686185218086) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335443) (lf 3424567) (lf 140752388063326) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1135039056553410672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 9372081019704308629600) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1153035863212032012) (lf 614443) (lf 614443))) (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 130854635749518) (lf 963870381587398710) (lf 130854635749518) (lf 130854635749518)) (node (lf 52232775721031) (lf 1022401787874983958) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 1153025968144105492) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 1026919677798285319) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 1144016568389894202) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 1022424878693253158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248755897) (lf 7674638256163890004000) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832607373) (lf 14630838362) (lf 14832607373) (lf 14832607373)) (node (lf 17114325179) (lf 131956025983066) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971941) (lf 1044959921273897028) (lf 59930430971941) (lf 59930430971941)) (node (lf 3383707) (lf 8560118009296671146032) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3359043) (lf 8560226106682844512324) (lf 319495)) (node (lf 3288670247) (lf 102266661453876) (lf 3288670247) (lf 3288670247)) (node (lf 119860392116362) (lf 1022407284762116108) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315693645) (lf 1153011674090078222) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 981884780365381686) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 140754333909014) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 1153012774138593302) (lf 2056419) (lf 2056419))) (node (node (lf 10268893333) (lf 1026920779524898870) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9371972912422530613306) (lf 1515577) (lf 1515577)) (node (lf 17114603743) (lf 124809335144496) (lf 17114603743) (lf 17114603743)) (node (lf 2056379) (lf 990899680899006496) (lf 2056379) (lf 2056379))) (node (node (lf 14966841505) (lf 17046683655) (lf 14966841505) (lf 14966841505)) (node (lf 4765294659) (lf 139654889193596) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 124809335472216) (lf 65427989127239) (lf 65427989127239)) (node (lf 3260687) (lf 1153035865627951152) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 999920077514719312) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1008905279020630068) (lf 12416589993) (lf 12416589993)) (node (lf 12396716473473078722576) (lf 1022398488803180558) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958119) (lf 1153035863346249742) (lf 1958119) (lf 1958119))) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741530132) (lf 9371927874227233570870) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348809) (lf 1022418281220735008) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 990906277297782806) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064576834265098) (lf 1035930177937129530) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638576115755) (lf 1035945568885194828) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345490653) (lf 140754334187576) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 6789194542823244169252) (lf 2089087) (lf 2089087))) (node (node (lf 999903581216882830) (lf 1026940570868416602) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926090784102505085681668) (lf 8412697199984778100822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 1152999579327774732) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195163) (lf 990906279579484216) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 972891881338503248) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1035953267681312868) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575462789254) (lf 9371972930014716657754) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175145129) (lf 855787292689154060) (lf 16175145129) (lf 16175145129))) (node (node (lf 1812062219) (lf 3391835) (lf 1812062219) (lf 1812062219)) (node (lf 129754989887628) (lf 9372080995515052818484) (lf 129754989887628) (lf 129754989887628)) (node (lf 981902380672499858) (lf 1022413882368851988) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132506789224625) (lf 6789194534027151147028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516071190675) (lf 819754097153851444) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 1022425978070679588) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001689) (lf 990906277566218266) (lf 17249001689) (lf 17249001689))) (node (node (lf 12684845197) (lf 138547525812300) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 16912449620) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397715736690848) (lf 17181925564) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17248952545) (lf 936852087726800934) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3326265) (lf 1153030369009254462) (lf 1089541)) (node (lf 10847144904496058220550) (lf 1144046255808168048) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 9372081021903331885156) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 1153049057351761932) (lf 2056429) (lf 2056429))) (node (node (lf 148435143614470) (lf 3457381) (lf 148435143614470) (lf 148435143614470)) (node (lf 1369155862660448272) (lf 1080963973643862070) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 52232641470487) (lf 1022413882503069718) (lf 52232641470487) (lf 52232641470487)) (node (lf 811059) (lf 1153035863748902932) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 1080962875676033076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 9298122885732774887482) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980386013) (lf 124809335062566) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760913395896) (lf 7969822190140798730272) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 990895282853200012) (lf 15033491552) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325175) (lf 126458870415456) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076771388835266596) (lf 1022435875957178438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 972880885416919088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3227973) (lf 140752253911108) (lf 1368199)) (node (lf 3825541157) (lf 9371783757939645825076) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 103363489062924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974509) (lf 1153018271159943182) (lf 1974509) (lf 1974509))) (node (node (lf 11879456911) (lf 3457393) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 1144014369366638646) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 103364428587034) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 7969822184643240591382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 1135007170581987382) (lf 12416393365) (lf 12416393365)) (node (lf 3825655833) (lf 688204) (lf 3825655833) (lf 3825655833)) (node (lf 1144037465621479638) (lf 140749300523056) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208915598884980) (lf 990900780410650656) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12819062927) (lf 125351037140999) (lf 12819062927) (lf 12819062927)) (node (lf 13624713411) (lf 1135026961187029076) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 140754334449752) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 140752253747248) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3260753) (lf 1153049061915164752) (lf 1646727)) (node (lf 3959775267) (lf 9298122882434240004148) (lf 3959775267) (lf 3959775267)) (node (lf 123159329702032) (lf 1022408384407977998) (lf 123159329702032) (lf 123159329702032)) (node (lf 62129454063665) (lf 140752253468686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9371954895824997842998) (lf 101716973740181) (lf 101716973740181)) (node (lf 103971162662587912732344344) (lf 1022424878290599968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 1044956069896192022) (lf 8523800663) (lf 8523800663))) (node (node (lf 1794203) (lf 1135009369739460666) (lf 1794203) (lf 1794203)) (node (lf 11585104751532957909018) (lf 1144034160575987788) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025179297) (lf 124807724630084) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093884496544365527102) (lf 1153018272636338212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297089471455625232) (lf 1135026961187028997) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 9371927891819419615318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 1153002877862707212) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178785) (lf 140752253812792) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 120960776110168) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1144039658134208519) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 9372081016405773746266) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 990896381021896716) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 12819243151) (lf 8043618185729653817398) (lf 12819243151) (lf 12819243151)) (node (lf 48933972254741) (lf 1022421578950361108) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 1153022669609173012) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 98961684070407) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 1044959919126413348) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248985321) (lf 999920073890840602) (lf 17248985321) (lf 17248985321))) (node (node (lf 12684894357) (lf 139647037456460) (lf 12684894357) (lf 12684894357)) (node (lf 4228341815) (lf 125358687682646) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1022435875420307518) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 1153030367398641702) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3506491) (lf 1153040264614051902) (lf 565253)) (node (lf 12282306727) (lf 819754093328646196) (lf 12282306727) (lf 12282306727)) (node (lf 14564335817) (lf 16845865059) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 7305586271203111387150) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3178857) (lf 1140973581) (lf 1140973581)) (node (lf 16174686377) (lf 119858981978166) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 1022424877619511318) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056437) (lf 1153006177068728342) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 837769595174993974) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 9298140900131284402234) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 1022418282294476848) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056315) (lf 882808891795603488) (lf 2056315) (lf 2056315))) (node (node (lf 10805797007) (lf 15436128358) (lf 10805797007) (lf 10805797007)) (node (lf 4228259873) (lf 126459138850916) (lf 4228259873) (lf 4228259873)) (node (lf 134705543946405) (lf 140752723689542) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 990896383437815856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598023) (lf 3162439) (lf 990910678565584966) (lf 598023)) (node (lf 7046897705) (lf 1135006070465986612) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 1022425976460066828) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 120958896685070) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1022431474957811738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 972880883672088598) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 1144014369970962486) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974297) (lf 15301640268) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332689952801) (lf 1022421581366280248) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719037) (lf 1153035864554209312) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966513807) (lf 139646903238740) (lf 14966513807) (lf 14966513807)) (node (lf 14161633475) (lf 1035953265466703956) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 17181728988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 882808893406216248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3473749) (lf 1153043564893814872) (lf 1646725)) (node (lf 11879620749) (lf 9298140896832749518900) (lf 11879620749) (lf 11879620749)) (node (lf 1080987069898621072) (lf 124807187382286) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488242360368) (lf 6789077440436839301140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 9371981917422762115126) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 124809335013408) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 1153011674895384602) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559963) (lf 1144037459110920268) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345474265) (lf 124808529936464) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358887615) (lf 882808892064038948) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100813465) (lf 1144034161046044762) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9371954913417183887446) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 6493974566855176880140) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326241) (lf 936853188714823742) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p37970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ca4b7c0e50d7e1b1c39a826f05622f7c04690f10c7a1b3c36385e500b21b6c32686bf0e6a0d3c3a5873f0e9e34f44b78a2b07420f0c47f87549a7b37a469e85d11b81468e363863d0d7e185434d9193887e1cca8c7c0e3011946360588294907720ec6cb4bdf8d8e1afc399815f0e6920ee5ef86bf0d8e20ec39a86150e6e464c8c6918f234613fc8ce51a38a121d346f0856b1bca465c5d551a18f7e23bc3f1519f8a7e2fba8c7c6bf0d8e20ec8c78736a33b37843a68538a31b1b1c35f883b0e6e1d348c686bf0d8e20ec39a91930e9635bc30a8617232a0f041608d58a32f150c5cf511180de08744c7c8070f6520ee8ce87310c0e18548c98bc1131e20ec5efcd07034e378241dcdd7107637840d68cad093e36cc1fec04707f920ee6ac874b0e7e1d3c5958be317be0efc41d914e8f6f1edc08888cf0fb52e0627e8b0d80de4444447498fa32e464c8ce8697131e0ac43038615069e0ff46368dcd0e961d3c6d9845117022c345c383a12312453a4c7cdcd008e01046d98c6d08a2263a8cec63d23370af434e519980a60aba8cbc1af1bc120264748808a32b2874510808ca3271b3c31e86bf0c1e1a7413e85c2a3230364046518f8e9a463628385391bc1462e0d78292a313424c1e1518782be023244ec6f70a86121c288889d115e20fc48483790c521de28c2c2bd230719ac15650d5a12e1b7486a5181891a0f74208516d8e9a14b4295863f22d945fe8b28642a2fb05d48bdc39107090ebe3a58671075d2106420884d113d45e613b821a910f23ac443517781ca02328bac84d108122f646c88bca2e705dc0f447738e861dcc3598374a2e3430c478516f8cf60ac4154516d8d961e22891c747073e448a8b5c4870a7a143a8b4c8f51155459e37a86650ee1459632086d10a5d458e21e808ca2871d3c1c3908f05c20b8c8a147ed91da1fb28b0c7fd22bf4444037515d825202323d7c6630f5d233633187708c632334318515b8cd21e0a8acc66b0551455e3858782a2831d3c36a82e105c64504298512f8e9e14ac36a83888f531ea447950d78e8a1124328912e8f5f1d1444b87af21ad45560ba83828f5f22543b887af0d4e1d6a89fc9011129435e3a285130a22189c89f47778e861dda47fc8f311ea211a456c6f90ee9225e3a088ff12061ebc3d488f1112e435a3d5c7ab1159130e27684c287071d3c16d83a90705454e3a783ad0711454638981350699139e328875289c3139c36584e08ea71d0c3a99117229f1d0c37a86650ee5175e2cf85d6a29b19443aec6dd0eb90ebe1d78784a2970ed43c248cb8f5e232c31851498a9a165a8a3c7ab113944c63a79130a28b23d444b5143889a4506225803488f71dc423d8896820b02841ef8105006922ee45d8904a27f1ac43b8513d8b5216ac01a513b891a1544298513991f221b646c886ca26f19ec89ac8f311ea234a3cec79d0f9202d2899d09111a144c61c9876ca25f240c3d4889711fe1ebc47887530d56143a896c66322571d0c3b951298b4a1bb432c85c2a2371d3c88d51278b4a196c87b51258e2604d41a35117a22e23fa45dc8eb1175448e1678374a24312343898551026a13a23b8c7430ee1447e2878459223b2254480886aa23705d41c45119912a445e48088f0a22b19bc124511381ee0472888c8cf0f6d443e1ea8412a21b0114130820d045d0c5619a836a86170c2c3628314a2171f5c884c8ef0ff105be246852a82db05bc005816c81fb03f407d86d6a20f00140038168a20b0b541c0510385a60d1a845c71121153d5636686d509bd3d4e7a98f55083e3d6a7a9c42108563d4a880c04302ae0232877c5dd086e43ba87fc5a70bbe190a87ec6eb061d0fde2d285a907ed43ee1318261052143e61ed8410a1ef1d3c32150f582be110c87850f3801e000424f83eea1df015c8774f2784ba096479350f180ae099404650ef849200cc20a50ed8d2611fa875c66f055543a602c843701193db67b686771ebd439e1b590e58dd60c4a871c2ff06d543860ce81a30625201e4778806a1bf098402b820d049143760078005000201bc20087b110bf23b442f50db8f5e1d6e478875aa1b31d0441c883f0f5e1eac478889d21af144428986ab21ab187c3ad50d38e9219643768766a1a3110404650cfa19e1d6c47887af107223741ba862d0d75433e30e86210d760dd447088eb107943360408508a197120c27684c0a1931c1428084dea18f060c0c28034a18b12343a685310896104a861c90110714306855856288f71ea4481447588ea021423d50bf826a07ba846d08d0a613ff67fe8e1708a23ffa41dc8ff12061ebc3d488f110761d5c35690a8a17b0d441e250bb826a138a85cc2d5062542de2ce864f07da12ac17585b6a16b07a4859c29f03cd42c60528215052d42be2768562a15b16942e0484b8e261b5a3d6c7ad109542ae84888a8a1531d643108374a14f08a404650a58e86429284fc743213e1ebc478909d10761ea448190a58eea1ddc353861b0ea942761bb86ad2139428e48190a191ea20ea84fc743107223fc1bb86b30ee942761bc86210ea9426e3a18895112e1ebc3d488f112061d4c30d8770a1331f244768870a12f1d14242850ea12b0f5421886e907f1424e4229091920223fa847c52f0daa0e1a846c493092a00d2845c5a70cde091c2f4508987b61062843c70d0f11) (ReplayFast.packedGroup 6 0x22bc437463191b218c2105c8d90415229e46c88d6904f23ac413487d91d621f242ec8eb1169210e421885c9143210c46448939086224a434c84310d109ee453827a90ab229c4634823914e208a40cc8a710312036453880c8f3f23bc3cf485191de21523f7c8ef0fdd1e6e476879a909f23b4450481191da204235dc8e70d75207647286ba9007238c35d480191ba1aea1e9c85107a51eee42783d284f7207413d420b9006082a3dcc801041501be3dd806e8f671ee403747b18f6601ba3d3c7b100dd005e3d380168f471e8c00b47a58f4a005a3d0c7a1002d1e7e3cf8016a4330fb432786e108b6029414b9217842a16da1bac74706e90df63a3837c86ef1d1c1bb437b8e8e0dea3acc7410eb11de63a187788a271d14289450f8e8a143a288c7450a2114563a285148b6b16742da45b78b3a16da8fdc05923f519a63a586688d7f1d2435f518180b246028bdc74f22f545f63a7917ca2b71d2c8ad51578e96455a88ac0572229444e0219112a21f0164887513b8e9a44ea0b7c74d02dd44163a79104a1f3016487c50ef84ce43ba124c0570491105602c84148833016420c441380b2104a208c0590821105e02c8416a113016484447878e961e1a3c2c74b0f091e0e3a587828f131d2c3c450878e96421a296c74d0a5914ae3a6852a87131d3c1c445318e9a14c2294c74d0a5114be3a6852e8ed31d243b442138b56084a1f0c5a907c117a62d385e8826f015409b411d808604722e1c5a50b8517162d285c48bcf169c2f345e58b4e17922f1c5a70bc508be022822e87eb011c1fa43fb808e0fea1fcc04707f10e063a78380870b1d3c1c243878e9e0e1a2e3c5a50b8d1db63a4876c8ed71d243b547678e921d9a3b2c7490ec9307e3a08c1ea3bf01148ef45c18ca6170290ac657238d45963a6916487ef011c1fb5095808e42523cdc79b002d484e2bb8508a42301bc08787d70f65483e20a85a907ba1b5a906c6d7020e4822248c48f092200d2905cf49203a158481251c3828e00fc8e152098c82028c89e5207868a07841a452059e92480e7f383c11f7900a61ef844f0052125a900d0130ba23e628ffc6650ba947f606c80df0556437c14951fb87b6104a8fcc6c10d921cca4c8c5a7048e26428f2c6e90b4a170c39a826b23c947de374860f0e65307e3a28743183d47a68f491f580b213828f9c5ab045e0a4a7fdcffb07823daa603c6f50dee301a8f8c54d2175478e1b291e2a3df2eec2a08ba48e7b1cf45dd51ed8e0a138c3618736a3d704ac28191ea9e533d3c2d88f28a3d31c1427091e909c547ae38284e109c610cc8f4c3dd08251cf629f8bb08e771cec35e873c995b141465651e782aa054c39b51e58e661cd40af836aa3c70d8c04651e18e0e185c1b18734a3bf01d4012822ea3bb1c1c1b28129068d20e63a08838a2d3424445848f3a2d223ca8edc6c309921cda3adc6db0c9a1d043ad51d98db619343aac7410ea9475e2d389908cd31c04334493f87460e8449f43af8e020eba8eacf851d560bac7f351d3993a34441758d5ca3a3010c02286eb2171424e84983c48eaf1d043ab49918c0e1c0c4c851cf8c0e199c34e51cd890e150c28850db8a861dc241cd0db1071472e47e87ad0785470e24f91c2a3930b9436b51bd8dd646f28e3c041008a471615e8292a37f0b241a88326a37b010c02282d306c20c428d4c3ed1b5546761268d38a23b46fc0374dcd853e0e226d9c06f237e02aa334c6690f09264633385e492df15548ad4895912a2404454856292c34474229483b8e0a13fc39945c18b4a1ba430785c08e7f0e4414b46bf92de1afc02280410e7e467402080471b66265239fc6bf0082011c4b786070bd620ec3a5873f0e9e193436d91a91b9a36cc4c8896107421d4a6e6c6db0c9a16744cd8dcd13bd46a635f8041008a25bc8cec697052522de46c88b69b9b0fb48ce85b29b6737346d9845118d91e76025879c816f012c05b48798cca174a3dac8e90f6a01ba3ffc87903ee210c3ff46bf8d7e18f415e86a0931f01bc4c7821aa3471b6c326859d062208542da919d8eaa379645a88eb11ed375e0a9808c9adf46a427d4d2386ca0232683cbdf144e1cda667c8890fc323b43f04cad8a0e0232513c15b144d237e47a88df0d751b1e25a89aa8d7f20ec4b791a3233a1b1c35f8d6f0e6e1a5c30386170b5a35646eb91bd011a440409c836902b6054c1b28cad1a0e333c01d80eb019a01346f28249221a00cc69183f904aa36cc213849f0f6f1edc0374de5809a3564066863d05560aa40f18de5096615748dd91a783ee469c3f251c3a386044444587d791de1f5a8cec4732339470e21384fca38301bc05391bf9b821eca6b7c6970e6247040718d6f237e35628e0c7310d2e185c6b78d59237a02340ae91bf8782341a8dec63d236946ee0758122a37346e429e853f174d46e65de8543173944262a08b9a8f7f44243df51b788e602328dac05300ae0aaa8d9c39f160546c616582cf149546be1948905105f23ac41751ad8dc6238647588e10d752236474888ca3571fdc3e4c8ed0f9146a644691a791d21fea8d2c3a107462a9a6f4c8731b8323bc3df4d3d9762150c5d24bdf82ba289e070808c92df20ec8d186cf0d8e18f435f869d0d361cd45ef826f01ca25bc6e0808d21e201642f28d3d144d25be4b78dc1808a011c6f48d230b62)) (q (ReplayFast.packedGroup 6 0x10dc20b535d90861f7a9adceb726b303b49894845908a0f12842c67721094d5e01e85f30bda44429aac08b010611f29a9c649226d4d4621187b491ff42f447f934f8c924d3636f8754a6970b4c98353498e2219bc12385e4a68f18e414853458cba1bbe377876c8697095c01e804d027e457a1a1c34b0d9a0d0a9a1c14701d612d409253418996142299fc811046d4cf608887d90f994cee0758110a673083c11753378afa142299ac5bb045d4cce087800b014d0cee37485c286630cec19886d6a6631f04053532f8b7a0fe2996c0ed02214cae26c8410a6531f8c993c7d702214c9607581110faa1f8446c5323843e4c8611c931f902220123eec80d0fb94c7618f8207047143ce1ea90f30c060fe298ac09126294c6e6e087caa633196c32152df821e4b7c0915315816a4c543e5531781e205ac09187e50fe14c566e080a8a627024c053816b0fda1ef23b9d09121861dca988c6d30d920d22987c6af0d6e4c3689590a306e94c2e134822ea26f44dc3aa530985920d4417653078e0e0d12982c13d26074bd407893018f9a1f940915163808e458a810c5bd07f92f5e243848317ad3d0e81090170abe3d0a97fc5410a86303297ec61b22554bee3598374a5f303c409052f78186030479752f5812e02d2723c0cf018a391a74ac03b007e00f474a52f3901a1eca978c7b310aa17fa977c49109c521e637a914f117621e2976c6d509c54bae0838034a1e710c487952e9840e086a973c6df14f9467e602919f17f14b9636d8752a1571ddc8558566874f0b6c1d352e38906129a970c10f25bf1f5c3f152dd8562029414a52db904e0bba96cc2c925394b5e12c915ea5ab193c95752d38f861f6a1d3c3a707114b46224845aa59f457c44784f8a56f1c1c95b438185b60e9c1c052cd848e0d32965c6510eb14b2635886270a1d4b1e1a882c906514b161b092bca5871a9c3aa52c18cba1d9a95fc2db0dad4ade37592b6a57b0b4c87e52bb8dba1d5a95cc6ef0ecd238e386867111c54ade1b08736a56b18843aa52b385a60d8418652b1890a1442957c3ed0b6d4ab61c682d5070d44161c69104a45b1bc491652ab8eaa445c3ba52a98e1e1b5a953c62b0a1d4a963288b7a87030e240cd8380a547026c01a52a18ca2468a94fc22d0b854a762cf86fd11c14a6e2248b62a5331b7c3ab52978c3a1d5294ac80111e14a4e3da87cca523046c04644c38906130a947c2cf06ed4a3641586baa517188c3b850619dea12d4830528985aa0c3a943c70b0f110a2e1458642a50b08b4941c65b0b8d4a0636e91db2232435293fc61f0ea949f60bf9142a4f719741cd876ca4f30b5436b5277a28e24243ba52758db61d52939c223052149962429264a4e3056c04652638e06498a934c6dd0dee13b49348564a1371b7c84d526f8c061cca936c3d907e9426e84d850f0c3e189c935c755222e1dc2932c6dd1202426c287890324c949a645588a90f524244933c7550c361dc2932c6270ee1498e301925ca4c3451c288525fa22e1d5292ec66f0bc5496e44088faa4b30f5420852578eaa45c68b88376a4ab0fb4251845324a721b443f52518cda1c2421a84430bc5493e29b8764a49b055c1b5524ba28a143a924c73b248f1ccc375836aa48b0fbc421806ea48710d421b8732a4833d8c7ac84b51d8d48fe46f8902a4431964910523d87da452a91dc2730c3148e6137836aa46f1ecc91ac819046948ce12987b4a463468c289522f85960dda7fdcffb1fb1447e327911ea297452c86a522d845a0c32915c903228a4352480d1450f522402914c3ed09da120c37084a2a44f1e7c3e55225824a488e3f087a6a4431bb4856521f8a6e1da290ec67124371c043c151ff889223128fec67122ad47ce2d991f1894647ae44088b8a3b719443aa51cda2321d5a8ddc65122fe468e88c8754a2ff121c8bcc4490a1d45ae1388618a297128c43e8898a23f0fb42d950f387aa1052871d1470a1d435622490969b6700e46d950c58e82468a85bc74d22fd42a63a2911ea13b1d04867508f8e8242a2846c6e3216d373615d91fc944f16948f9496f80e647aa44ec747113924063a090d491eb1d3484648ef8e824272476c059218923ae3a7908e91d3167c8ff48e78e2647c2472c6cb23b5238e3a5914a91bb1d3c6e648d9809a46ea43cc59f10f1235e3a5896e919f09bc51348c98e864732463c03d22f123163a2916a862b054c18a48ad8e8622b2461c42721e522d613590e286f31d1c1bc45b38b3a16ca087c03b021d174e2cf85d2843b00f410e421f807a087a10dc03d04350fc601f83f087df00fc1f743f3807e0fca053c039014d02a601c80a8815700e40554125809a0492091c04d0245049e02681268243013409041138076044a05ac04b016908de02782368473013c11c4235809e08d211ec04f0479045601d8114844300f4110423b809e08ea088c03b0221100e0288402880b0144202440180a21002203c051080d1dd63a187748bab167c2ea48b391ea22ca400c90110011eee48087ba8f7324043dc47a3919e1e8a42cc8cf10b1205e46788169017233c40547c3919e1f0a457c8cf11891f3e46787ce90ef233c43b4865919e21923d0c8e90f41218e47488c290af23a442b481591d220523f2c8e90fc91f6647487d8909b23a4431482b909a20aa1e9c8af07a52206457888090df) (q (ReplayFast.packedGroup 6 0x51163eb8114a88700ec01f8ca0a8830c0c9f7543f809e012c63b543d8cee4db2a1dd43b1aa2093c69c543b84ba094c692540d886a5032680cdd119fa34042ad8cfa9ba337446e1855d1b8d37462b0855f1ba1328e6528561194550e63f38122a86f1a5c91d543581da470aa19cdc50cee353a647c079191d50c605f915ea85f031c04980a70f7f1efc0fb53ef8b4a16ac9f7542d9aca35842288c54a85716c467b5429827a048aa13c8590fcd5096028804d1981508e36486d10b4e16a420984e4a8431b2436985a70b5609241da8346a83f33fc6e285611b9d50762d285ab04da08ba8f9c64f07da47caa0dc46307da369aa0ccdb1093e3752a0bccf7093e33f2288c53d090e1442a0ac2c50d41504e03c808301be039451354118b4a169c91d916b1b75502ea058ceaa81f21543d9540d8b4e16a42658414a817174467c54099b82029aa03cdd51b96158468254058bda379a9edc04327b5500e36486d307660d1aa00cd1f19520bac6b553ff8b4a169c5f18be90bda2f9a9fec5a50b4e01dc03a8618a7f707141a353f99ad60f046a853f79a1a16c46b053f599fe35a41e08d4e941316942d38a07140a17b450453f381be11fa9f8c0df08ed490e30a869aa3271b2436084412325061636486c12485060e0c2818322794fbe135822ea7db1b8c2d882eca7d31dbc8dc8ba8a7cb33bc67482eb192136ee6828d6d07823552664cdbb1ba212d466453e184e60daa9edc0f9013a44f294fc5a50b4e02240438618991f020c07080db144d2c36220869726cd24be378929e923f150c29f8b3292232cc42a08b3a80bf013402f8e428e4f2c3427b45e1a21a177e32d90ac82030554268813680bf0404375804f1ca2017c19c8e590202014473591131c76177c73990950dd21c94734910d0bc239ea2efd1131c76013c728805f067239640808727093e177c7344727809e394448f82eb1c9e1ba488645df8202014484a8e6a80bf04040288e6b00be4254734405fa7b638ec64780511cd6177c2688e7309b239e42568101009e394424f891100be247c9f0892f0b5a443472785b105d639ec3938e58a7c301542ae855b1c9a39bc0a880e3011a43c41308e5905d6393a02fc49f1cf212b4003805d00be0b9c08987df112613dc2ac855d0ab6393473793dd81c611da9edc1010dd6444a733c3d507f1323e0288e6b0bbe134473984d91cf212b4080804f1ca2103421b84330862437c73d8e6f1cd2393c2ad85b1125e127c71d8e77222606843788597140524be004805d00be13dc1f98859111d177e080804f1ca2014473590ef1cf624bc7398c8f0112022c09b802f01ee177c1244c8f925e39cc0288e6b009e39448778e7b191e4f9409b4c8f820201447358031005e03dc20a85df9c760144735804f1ca2177c35e86eb212a1ba49ed8e691c9e127c2d889d6925f0144735804f1ca243bc73d810102aa04dc07b86eb212a1ca43748e3b1cd2396488685e19c9e0bac2d8892e8203013c72880511cd6323c646810102aa134421a8e67026e00c49c785e10829399e02a8341067a0ce439a85dd241d04069f08e4d009e39440288e6b27d24f740278e5100a239ac6478c8d1cce00c4017810104924fac04584149ccf05440278e5100a239ac6478c8d026e4fac0e382111cce092413182651cae0eec72c53e9809e39440288e6b191e32341a0833d0dae4fac1ee8419009e091c72853e180a239ac6478c8d27d24fac9f080511cd6013c9ee8e50a7d7135c26e86d6a7d3013c72893e900a239ac19e821127ba09229f4c26304ca4f9e72b83c11cb14f8e3fc87d7021d4f860278e5100a239ac9f190ef27c24f960a9873aa7c70d0419c8736a7c304dc877802f0e764f7e1328248a7bb17742f08732a227053c88953db845e443413685e48d231c6439186d68d131a443448642a7b3015402981eea7af061c9ead3c122831b548a053b587da4ed29e9c6f922554f46017822ea79f1f3c3f946a58e0e0d1a351c6a50c661a8a291c6d50a460e229e6d1190a294f2e16486ff10014f2647c88a70cf14506298844d22814f1e24684dea1b71bdc86d51438a46450a9e2c65b05294f0e2f58678a783061c1c452bf8e9e4afa9dfc54702dd4ef61d1912aa77744ac3148374a51b4c24164928ca77349b41fa83d509bd4ede45b889aa76b16cc22993b390de22e29d8c43d07f94ebe8a388fb0eb14eb63a5870d27570b4c36b53a98cc6192c2318678a74f17ac158867aa74b1b3418653a3845a196c14848b39166234a9d0c2d902320c3a9cfc6cb0e714e76383836122054e6e0ac8508a53f196c94f5399a26619e29cbc617238e02329cac10102064e4e392871b0dad086e175821aa72304dc9c7c10302021b5a9c6c013001602d49c5c4010fa721a43e953898cde0aa29bdd37b0f4d4e1e24f80eb02251ffe06787ff08d94e1616b82dd06d54e0e1708386a703174411b537f8ff607da9bec0c70072050c08a87db0f86457c00280a8a6f71f8409053798072032c3d345b98b720fe29bbc30302394dd637885c6a6e721a43f55371893e0f3c1f7536f8cda1e229b6c7b310460ada83fc56120fd4d5e129804f007a081c9ab8237102220143d385f704394dae99f8804a6d30fbc42187c6a48f110421f808b0112491a9b3c0e508fd4d9604580870a114d8e090801104694d860bb852aa6bf) (ReplayFast.packedGroup 6 0x195c34f5525807e215c3da800907dd426605f80910abe02d484c846c8f3b1fdc005879caa4718cc1485521808e037c046802707f1547e38284e8a1a309c486840a18142190aa8ec0e308fd546e2ec8412a9b3201ca6c551985ae00d2a8bc3d52835545606c8476aa2719442248452a31f05448c755118f1a456a93cc74f24f1543e33883b90f0943de8a990f702f305ec0bc913ca26b44d433e550d8d861b2c39b48e589c21c1447284deaa1716a42d386d10d92137ca84c4330825541e06087cd016d54162cf86611195540e30193488ed31b9c3b4550192161ddaa7fc90321424a3aa7ec8f9116e16daa7dc6bd0d9a0c3aa7cc16b0fda1f52994c0eb2651527621283cf29494cee09d933a90e721cca4e54f78fbe224c27e54f59b8221d2a79c7b50f9a02d2a78c7cd25e953bea0785faa9db024405f80a8a937162ca4d5235a46a1fa2a75c3cf296953a61038234a9cf00fc212915ea60b0304982401b8046006c0ac843f0119539621a808ca9c715840fb54e18072033c09e804d29bf1ec4a6ecdc128b9536e38e872901f91efe3df80a8a9b31fe40fb54d7a2be535644784faa9a721a403754d190be101aa67d15f299b1ff40fb54cb8ce611d2a63c031298d4e3e3908717271d484e21a815d0996484aa64c43b07e9447604980cb223a5242a63c4d1082153160929427a6e610129a1c49f079e4d0ca1383f2a64f13e4993888aa7c74f8c0fb54c388661042a60c43d07e952fe21e83f8a97b10dc20a54bb83560a52a5cc5df045d16ee37585baa96f0f5421883f4a94310ec28454918196524243ac093015121ce43a8873109a3704a5094b5883e1002a59c13d234e048aa36c27301194ca609d932928d952c619c94af84ca0daaa56c0bf08a24c52a55c091017e02d2a54c60f0ca61a72334c78d0cd1529e21a8410a94b12ec2004337866e0cb436b54a384da43a23c3c70d0f0d528600780a8a6a301449a8549f8036008c0464305841e0b9200cc0190042023217ac30505ea1b5aa4ec41f08d94cce6e09332a93710fc9ee549987ae0fe2876c4410b0643b2a4bc2f5045d0c1e08e82f7060e1b5a996c14326594cbe21e932e8f6f00ec3db5495879e174420154938122524622880a8a82b195ca0a548f887e52362c4847ea9171be41d18351231244aa9a2c397268952261ec83fa85470a8c3215487896a048aa42c0ed05d6043a2ddc5bb2219520e40c8238a90300cc117547f807a0504026842f25ad51f609e80f1234e0482866c085219951e61268207043d4c9609d9324800721948af8003080151ce0fb910b022149662189258a1a303948685463888211e2a2bc03f084e457aa0dc43907e9477e1de8d72a2230efc6a14dd1a1f60a641a3824898c3350c1e08d5c949331842b08c62948b027c89e4a0999c2158466f492b86c24fba2cdd4730cba1b041cd87670f161e4c3ca945f0eda16942d4853507f6477c2cd8297261624ac0ca830302322822520c05500ae4c4251fc29f05364c1a504c641147e1cac520913d00ee01c423f8a451412363a522c5a50b520fec4d285a5138a26eca0d8984948302ec0514a3f8d921b0439c93fd241224de05d913c925707c436986c103620c3c39789211256246e0b8891a92571b24368807700b201c423f84e50aae37444db492180aa03fc48dc1732279166e2d285a907f6477ca2f86d10da61b040cc80af035609fc8a983132222518c48d913d0b36041a48dc5a50b520fec03b8921126224dc495891b28ae506a2cdcc9d0286015489e80e9021e1f6c40594790b36467469592e91a21166e36086d30626166c2d285a722d61cac2208a3f28aa29445418a8b150a29bc53d8747074a0b3c8a786f90dc2121491f4a3f8b4a16a41fd8a451482292451f941b148551e602a812f2279518e369945f0da2169c2d5805721f6092489e9453825e041a888c27f28be1b4436985a70b56474c137872d2222015c124833928a5444613f945f0d821b4c18986c90da24444a2b80770112022c21f913d0e72041c097836aa3bf517c36486d10da616942d586c1052a0a440cc80af0356518c9f7941d045e477c39c808b010e44f42848131020d518e36986c1061e0d3c3969462a8e751cc32e839b0d821db43b3879328f20b9c3c5945f0da616942d385a9031e06940d083fb052e510c18792c50e5a1cbc86f8d8f19b232746bb8c591a56360c214947d01da013c1298147093e470c08793ff0faa1f6c3f6915f02d602fc29f8c7f039a362aa3ec6d10da6023c04b8093188a014c0e29452a8f7072c6cc5479834a51de14b930b052951d6648814719f951ce1cd8cf2a8e3217c20140ab88a2032c055546f827651b60758120a8d71b2436981cb038a0d32a34c29f1901519e2d88d10a8a7041c89e544fa89e36bc2128dc8a33b514c8ce8d1ea223510c6c78d11193a35dc6958d7f28a6513c0a185b1009e081c0679110a8cb052c0a18ca4a8c7510c2d385ab1b1e350c6ae8cd9193a35dc12e80cd04d64fbc0a180ed08520b9c08787db22be013c0268d2b197a0ce412454618fb60442a2fc04500820a5aa2ec0c728b7024c053530b8b4a16ac9855459839a0abaa2bc58327e551566bf85611b05514e12c82531a11514601f803d1a29513e21684291b4d5136103898ea89711446d95449a88a1ec2a23c0c7019e3182999c7d72665)))) (q (q (ReplayFast.packedGroup 6 0x447c2f692af0bd6306c10a87030cde179418690b9053256d213dc78f04f62c8aae3c3b32b8d4f1643688b70dba447c1f686772a2509eeac4827aa20f109ca6b427b84f62d463c78b668f8b40a43968fe284f7578c36e86490eaa23dc43e848510e223f43d688f1227e23e4453886d0f1e1564ad5827b07860f1caff814903ee1fdc3fd87ed10c6441c3e2867d2a261a0433083ed07d6097c2fd47c588c21ed41aa8aca84f71b74324875511e223dc24288f910da22dc3a082b3056a09ec88f87c5104e2aa4b068b4f26120b2494e82150b8a2d423e2c39111e244fcad581632b5909ee1588449227e56ac24286490dba1d0433b951308b20fb41f580a50126516c3e087c510c617eca82827b04124a745548afb07224f12b06c97b12fe295c9488b4eabdb0fb4af6560b8d8a1b3439c56098dfe4272abcc35105dd205eabc81f7046e205c3fe56078bd64d222f4c05700b217a2a6cd4d9043958160b195c8abb303349b655b1872256c27dfc44908b137a6aec8fbe88db37a423656038ce21e22b00c53302fe4efaaffc467018e19f43138458ab6314cc0bf95b0abfb00fc01c845cabf702d48d5d1ab03ed57e63fb81f68f7f024c06387beabef0eec1e08f4aabeb4b8409055f381da043a9f1c0ed02864f8a885d10b03ed21c601d803f0951213e2a2884f10e10eae16d83ab071157062cf95c08f4b20643d255f185ba560a8e4c03100664722af7c6ff11c147ae8f585b6abdb12a49688109014a06c2af5c243269557a61f686e10b3a112432588b710da18c488f867508a54a461ca9290a5671bac95955e78e320c1a948c92f045a4e8c39686110c260aec948830aabcb14dc5e755e38f2a1e3c5e755e1848655f2aefc3b32599577608484a6abb70ecc89255d9877a3cc2aebc49f1ec1575605c80e6aba70e7c947515d83d607a405c915caba30eccae453b3a7664b42ae7c84f0a8920762518881103957360bb85490a55572e24686d68a8f151c9e355c98a9a571e09a81e885bf0b7c01a43798a2a18bc1bc55c5848e0d12ae1d1eb095122ce4598678aa8b5514ad555c18df62382ab9c2d72ae556fe33687090bc956f607c811cab77051ca6b55a58b4a196c94295a52b6d56e60228041051d421e33883b5876a421a9bac8470785170e9ba94c10b8556de94294c1125d2e163258647170956d60c88303051d56ce1eb844ea28345041c355b18a561b541c355af82ea56baad3c6e107da569cad5c4852b5556be1c895ad875a0e1290cc8b710da4862ad5c4490a294c6e053931b295556a640088b0ab4f4edc2db55a587ae190aad1c3d707f55686301959f8e061792113c227006956761eb83f48b8b1ba43019263296e1712a77c42d29dd566e0ac811cab3301642078034ab2f18fc298559587da2e32ac9c24727114b3638892ccab23121428a449780aa014c0f643df87be125aac7c057233156360ba8384ab171d1424288dea7ab061c2a493d4ab1305d41d3558787464f4a925d0db090e150c9258902a74b195c35051fd8d7a4e9254dca9b07420e7c56b4a9b965e0e8c54d454b8a9647f2ac2c6f92122430c89586292245560e1218212ab034d248458437230243e42975257a3b223c486190910db6193492b83790d6618a4895557f8c9a1b6c2da557d8a9255ee2999576aaf30f1419283270dfe52caabbd575218e14ac2968495089a00d2abac493089614a2ab9c223042555c60ba92acaadf0c2c9a3828f032214baab6c657052155ae3c787010f0945be3379349048e17ac8b755698eaa23c486183a10df2448c314925eaacf19ac15e86570552443414852b991e218a495c55658cae190aab1d08b2692558621b8410aabf14cc93e5231889248c2aaec1770a61556e39d858b0d45497e92f912aa36f11c48db53978c2a4e5aaa7c6492a9d408621f902090e7032c4395327828e4c9a183c157060d000e0288002a8e7050ca3953198b4a4c62907c059241d42a622490a8aa5310bca9454b381e252ca9a1c4212685247e09e81f69223247c488538d818a4e328a1c51722854c3e311930ea29712148a5523d8dc248f2513c635144d4f4e33193d2aa771084a9d5521887254828c7c055231d52160a29484aab3031497a5557818a02d2a4ac4292929521e0a09486a9270314a495555827a50baaa9c14302214c5605f9314a6e310849b8538782824e1a9c0c2532701086e12b821aa1e710f487947bb8b421eea105c5a304151ee62d187b887a716841e9554182aa5502a95c26d2a5516e622085b8aa3710dca8d533584da4cd2a4bc26b292d4ba612692e8991f18d464754138c6a504aa3bc63528ed4dde0ab9376a6970d849a5532b88664caa97bc0c525ed391e0688e4691d31bd447448d98276236246bc70b11ad017e025805e9ccf10c4733555188760fda9b7c70926dd4a163789284a3f710cc8fd46bf8c6e1afa887c431221d546616c9518aa9f497c9e9554d857a0a52aa5c39b0ed554463809510aa9307ec0fc808ca573430c1ba4397872e4ae2aa3d4b70bc55516420837aa61b186c310930caa871c442f4518784de461aaa0c4d3026d54fe46f882d064d54f621580d10f4d105e2198416aa7712bc20055398e1e179aa9bc2530b6254d6103821caa671c0c2f155318802003c05a552f89fe1382a96c43d204154ae2de822eaa53097c0a687b4aa4f) (q (ReplayFast.packedGroup 6 0x89c2e1552387624412a6cc1f103614f561d8917ca78b1c2c2aa93bf8ce24a461dc8788a47b235433e522d851e06ac1855161890a48f213dc79704f5433e1f68c0494c314cc2a4852b0d961b540fe8a6107664f64af083449e7f08341494ea190fa128a5a8c157023927fe0bf92ac92bb1d5c4acc82b11f922960fb804f22c1205e066825d299d18c6158869e8b8b1d041cf82cf0dfe433a2a2c6410dad0ea616786dd277d0dce1d493d486df10bca6b427b84f61e3c5e642d5876645ba13dd5e30dba192413d875511e2430c47b88f90f1e1d041b785490a6605dc295816f090218c416a839d2c1e205c1d9955f06e623842a28b710dfe2ae22a2c6dd0c921d5447b853302ee15240b7874111f223c4861852d088e205caaf83732c1e14ac24088e1114a09dc0fe8a6111fa1eb443688b70ab25834948854515fe257c57d957d044a1712452c6fd2c262b8a16ac1770a66152429586d503fa298424b81e92afa444c0d981b50512560c16a481786ea0b2c53646318a6605dc2a481fd14c218c41ce84972afa57ac16a46318e82192429981770a9214b4223863116ce0b9c29981770a9214b4223852b0daa120431f81fd14c205bc3a688a5102e0d841d99307092e578240bc6dd072a56947858afb180a0dccb044631a186448ca82863115950dbe1b78b508c630ecc750934a8a8b1b74324875511fa1eb447b882f104e0d4485e83c305de0acc15a810d102d0dbe3c78f3f04f6578c3c7854512b248b41ce81fd0dba19243aa88f111f2229c47b8631073a07f489f86490c520dc4ad58a0113fe45bc60d836f09fe572447381730daa124412191508c63430c89f86490e825414318895d05960dec0b193c5212e306ca818c16a78b14ec5e481e903d6540c9a4908b025202e450e860d21d148b636e86490eaa23c4861922d0c5e11241ba82cb150148b60fe86dd0c921d5447890c311f2229c47b922d0c5229b4165922f02c60eccae4916f174e4cc6b098bc8a523447c1f6933108b6114c917867707860f1c1ad942ea45b430c324874106ea541431882cb12bb2a4ca818a8e92b31514af1827b0f1e25644ae8f3f88922eca4aec2d306c20e74892934b0dba19243aa88f911e223dc1b7895c9d43091c5e4463190da22dc32486dd0e82167488f83ed0c61257617388a512b90dbe89f86490e8254141b8836f2b56584c5fb495d85a625741ca922c92bb091c61848a58b3a22924acd5e30c9215143c782d30dba1d54478913f11f222dc1ca95232b560ecc75048a590da22dc32486dd0e82447c1f693310c63114c33a86308a8b09ec3c7854511470e7c56545458f1e09ecaf186dd0c921d5447890c32c2e44fcb0a88f710fa23e443687410ab2583c79f929112b225745778a4d090a43540b38165059623841ba8277278a2bec37488a30a8a584c2588aff0946180c1f185de9147228c45287a10f860f9422d845308ce029a9e2c4850dba19243aa88fd0f5a23dc43e88f910da0fb49e2845b0946586c1e352918dba19243aa88f12186585c47e87ad11ee209c47c886d116e1564167912304ee4a445368351261242f41e182ef05660ad408694d8a523447c1f6933108a60d4433b83c29e7f0b9c13d95e30dba19243aa88f12186583c3c7961711f221b445b874125223cfc5778afb266257a279fd5e30f1e4a44173827b0dba19243aa88f12186585c47c886d116e23dc16791231e7e4cc4af75291ab6e007c0139290abdf1b743a08c17180a1214af7533184f24abc88f83ed0bf2231c22d84531012119c9985599aa321b5a79fc27b2bc61b743c786490eaa23e443688f1227e430cb0a81632c2e58642bf856f072a07f445b85592b3256dc1fd8f3f07da2f0a79fcf3f2016116cb0dc14b285d5666382801f004e00b40188033091e4a4426f95991786447c2f68bc8ac330e540fe81b7014a116c1f183ed250a2f0ab0bc62f0892448c5775615aba656ac57756138dba1d04b08c4832b81583e31686b706e9583636e8a4d14f20b3c9df555faba648bc52653bf890658223dec79b0f793a862ac82e7072a400c2bf85870b06400479e8fff019e052c9f1942f1d4206ac70b42d58a9255f4299817703fa00bc9df81eb03d202e447581370b22022423c427b84f61e3c591427b85aa09ea9cfc7070dd60d8439c4fab9bd23eaa9c1c5b107e129860208043036523ae28384ff026d0b561ce917c84f71e3c16a827b2bc614ec32488eb0a922d02475c6dd0eaa23c489f90d516211f16361939e85ab0b5413d857b0ade1e3c3e2839102fe23ac9c181b722a61134225804105c6267c01a47c585aa09ec2bd856f0a761e3c5bb83912bc61b74324875511e244fc47b88272562058cac492ad22a606d455c8a61058e0424abc42d5ab1209ec29d95e30dba19243aa88f1227e43542bc857b0ade578c3c7839105aa05fc9569153036a0b8c021811d00e6557a16ac3910dba19243aa88fd0f5a23e445b82d52c1a40641e186770f89449e0bb852c84f71e3c59195b1224e09ec3c78b76ac1b2bbc1a88a80a24f562489343a7830e0e9aa91c361256648b410a92af182d449e13d95e30dba19243aa88fd0f5a23dc41388f910da22dc3c783912b622bbc16a8a8106a24c241e182150562548c1479347224e029460b911f07da19dc22e42d593fe28041c886eb05aa441494892ad182e) (ReplayFast.packedGroup 6 0x244afd5719877e401ab8bc31f0471539602c94e4ae2b19743b6481d8dc22072753d00d1d4e127c80f5673ace601baa9fc2c90dca0d44a9f55d182c65742b7ac43308f156361d6958ca5535bd4954913b089a590245dd14f117623a2b89c827261d5c462198414ae1f0b2c36f8838ab331bac3a68641089a56622a2c74d0a8a14c2addc4830dee1aea3bcc6f50ef1089e24984950c72089a876c1352bbd1ade06595ba8d5f1ad435486af0d6e427222ec0df21d9115622e861f08a95c363288fbeae1745346f292d4ae131b6cab453d3874a4f4a93ac64f24e95c1e8a38909113e45d4b7542e185c20e22b82c6f524d5027604e8034a5cb193497255cb8e9a572ab81c6b90d621aacb2dc3a125734c34b2d92b90ea95c06375804500860c42b7fd1b91765089e2268226adfb14f45d856fb809e5132acbd5970f115b3e07696ceadf310dc209554d8cae5532b77d6ef223d5bde34d869d01ca11dab7ad637224210d447656f38a822c52b78c3a124bd5bbe6f2914caddb0e8c45656eb87424beab74d1170eed5b9e326875ca5c713b497156e58746453c58e52fb8eee1dd431492faadc7154c9df515ba3b223dc43e88f910da12141f692812a26156c25147918f22153c8ad56df89065b7ab70c48507da12a2970c0eb02764b82b6fc4ed09454ece1f693b325a95b76233845d019219f292bc3a124ad414e1f6905292c3191c1f6844921aa118c4b052778dee49dab6dc6630eed5b6633b862f08a55b5e167929cacfb59f488f55ed890a57b2b6ac6c32b991c3e37c870eada719243ae56d1ab5644648a655c58d8a1af4ae245d780a2013c2eb463188be18c2b67c1f5021e1f543ed87ed22be00140b556cd874244acb65d11725751e1e2a78786ad93183c351540fa81e17f2927c6e7249d5b1e86a93b725a95b1621a8414ad871c1439c56c1915622a48a290912cc21ac43ba518d8cae4632a36c44128d95afe331924aad7b4334b4856bb8a825ae637b88ccad6f0ee4b01c7012c051e1e1db8786ad6b0b2437288dead671be4b58c53f08f55abe29f87771202240a9dec6f927795ab63808788a89b0934a2653638fca20549b156aba9b60472b54cfd11d36127c7e24fed877e3fb2089c7db02255a9e88f83ed27655a9608e81b0ad471e8c3f98168ab5b05d4ad656a191ee1d52b4fd57f1bca4762b4ec4270856544ab4dc0eb0f6d5a6615e9697872a4e8ab0bc4870b894ad685087a9256a448a9b5c24d26d51d3e3a79616a55f1b84957569588524e0a9c6c41f2719573629995cca5531d3495452d58dc24b522ebc6f50bad447e370911e970b19245c25497841e525ab49c1430f6d5a4621f8476ad1f1974aa5555f8e12557ab45c0892d1557fe06695fea4a7494c22d568d890a120c5fb46598cb2170ab45c08108f15a263308678ad0f0f8c2f59220a5bf04ec96f568582ee079a96fc0eb25bd5a0e2a7921ca2e345c43ab5681857a0aaa3b5c5370ed559fe417930eacfb37943aa567b857a549ab3cc1e3055551660e79458a337195c335919aacef118c325867caceb198c33c432b809e0134195567390d2100a9d3c92f274e4e8ab38c46316bd59be2318a58a45748ac3bc566d80aa59ae02981e6acd310bc3da5667a29e2f1ab32c66b057a0aa2b31c66b0555598629f9178a6d7081c9b5821eac3f11443df470f859e0e94b0f46098c7218fc34e45e38502190a206c6090e1e199c20685e2903b16741f6881cacbf14ccb19565d82e602ec0f542d18b460b4440046f1829e04da113c6f1044d596e986925eacab121430e52a98b4e4aa2ab7c0232ca94bf622093f0907320e41ba46018cce180230ed2fd0c3a188c92f522da45a55bab2cc1ab051d595e3248754acab01cc08e565384de440294ac59d252a4762b28c6631771593e02a805303c94b6e96d88f6ac9b42b4a5b925ca5531234954564b890a120c5f652a791ee23c4470913f254d18063298600ac93110423b554f8cc6553aac6c3932b194bf63a088df11c2240c47b92fca1b7198c86d56218e8a1dc448296211205591e16582f08ddf0e64377489991c2226428746018c021a72b22c6570525590e1218344ac831b5416f844b0a614bf697e875482fb05f42268530ac7f195c14a45d78cca175a93fd1450f5249fcac8563d8596584ab1dc2cb252a4d32b1cc3fb088958de389848d026a1544271563581864bd216fc2dd05bd58ce0bb816eac6303040fb562f8742427ab16c44b089a517c01a562b8a6a4d12385c70b0dad05be2a8816e844f170c11342f985f21b5a294c529033614c2849d093229d551e333954688f711ec86a50bf876642faaa3c6012a8e42b2ae1c64f2b864abab14d14721a9589e75c907d093e415ab12c4850d75588e0c39152ac4323848a292a68d771d0c35d561fa61a55a2af4c747214257a293bc54324c923262a1927711914eee1d99102a61f20f49dd46bba61e1aec4709175277724149dd530f8c5a4c3ab0ed58b120558663e480b6ac2f19ac3215615a04a404424f8eaaaacb19acab2560d886e1382b04c4e309c2123c20955f59ed23fdc1e08fd6abdf0304a3e55eb8aa60ed29e0c3b1278157a6b0788deabc7120c2e255e188720ff2ad2c0eb027657d2911d2230245560e169811b06be0c3aaafc66d0bc54a1e21d83fc8b8f19c41dc92868b87011c02285c6844f))) (q (ReplayFast.packedGroup 6 0x13ac2b185a5214f22ac3d492bb17c502b689e8635052a02b4853537d847e4df48ec94130bd618d4174863b238a1a74397879726fa08fc2d385a908264f1aa09d37d047e4764174863b0c6a17ac8e2869f08661a743978797047e4df49e3cb99177a1b245b388f710fa1b6c8ad83ed2dbe2ecc5d391cb8aa24f1a691d1cb23b105e60bc8386847f17ac17486c90c7618d43608a3d147208fc34d869d23c21cd48c980e51a4508fe1748a39147a08fc54b9411872a4feaa02c1ad27e94c4636486d3068e0a6498853ffa85633a29fdc361057a1b4c360830f28064fec9d086b3833a0624904423f8bd618d417386b3047e4fbc14891c5857a0ba28d4d45519e508fe17487970d821b2439c823f0d320b9c98591d3185e1b2436991a91aba35fc679855f23be362c14c9206a3530b9c0ce9476847f28e451e82e90c7618d434f843f280605749fd80e3047e02328b2c1c706911ace2d282e705d21e5c36085eb0d921b4c2d586b30e724594117910d0116021c1a481350a11459617485f10506350e0d7975c922b04bcb9e46b38b4a30dc17485a90d6606bc5c683fb23522faa359c2e727de17c631a91c48ba716942d385d28bab16ac2d491648ba72a3c2f68a9287ff19845e442e98b4a169c48a82e924761cc4396892b088210f46ea8db11b960ffc5b68d9308a2377c0d78c6a87ff18d424f8ddf195606ac0d6829685d324541b2892b06c20d8c1748559069e17c436486c126fa350c399879504f6191c31d86350b4e4ffc5f589df13c629d44f08be713ba347c6e986db269e198410c88f911ee22dc45e88a7104e16cc33c867b07c6109c22f82b1056a0a4c35985d50ba608c41ff82ab088a034c04646b38d661bec17781470e4d350e3978d431bcd4df62d28bc2999b0b2c1764c8f85962002174c2e91443166c3cc45f3992e127c6a342e9922a1b2436886d30d9e16942d386c105d24ff491d873100fe11042f994071baa372c2ad8de31bbe063c0e481cd034a068490645f3922a169c2d282e9125648ec21e9451086e106c1b087310bd617c431a8c25142230a454586470cc237546908dbf0432166c617934f1b2623e4453867b05620ad414985f3034634122f9c14b077e535c6d184b5066a3332174c5f10b4a169c1748c25280a30a2174c9151bce47e42f885a70b4a350c61885f306c22a3c5108a1d1256348412c84eb0b3630dc9a786df11ee21f464791e30a0230149ff84832c260ba42534c8f8b4a287c05e8c8f282634146e581f308c636cc0588c6a9a8724ac69085b12aa236c248ac6c90da61b04ba694112e9a5d7cba2929f0be21cacbac8d43122a1e542f59756922b161c2c1855914820c5cbb19765019a09ec15983c118c2359c6b289150856507413683090512458c64c8c55285a4df2bb2c55919f633bc67e842b04b605341ae8837112609ec27e57638b0e160c2ac82e7283a09ec15a82b3122a0f049f281ad19e524566868d6719de359401e814b085613f4447915f00a2013c48a8d631a4e099c8744d438f325d643b18d42aec31b2436886d30d9e1b040e381c12419350eba28d431aba0eec1d98d72aeb3166cbac575f8b4a169cbadc08501061862bacc7992eb21e642d2974d2e8a09ec5f185eb0c6a5d6c42e957f042a0a44149975d83464fd2badc8f723b15d6613d8beaadf3169c2d496f8ae8b169c2d2974d0d921b048b584430e6e166cba257578b4a169c5e18bc90c8e198433d88d30f5247645e75165a18e45929fdc6c90da6072c9fd5755a7f2340aba9c53d182d5d460d49208ae9f19dc6aa574b8d921b04ba5574d8d921b042cd974b8e6a5d163cc974384f62e62b9ec1dd24115a8639a873909fe1e62b3ec09f047d514e36486d3053e0a6c1a2543381ee4822a01cc6119e543de31d83b3280607141564a37a866376a2f8ca330be22d4c51b8a358c761904369863521ed17c636486d30d8217c451a8c3d28235cf439b83450692110c0e39410946b166c51a4c3d8d921b0439a4a358f3228c613d8be88be317c41b08a948be30d3c2cd8c3d05ce17c4a3b8a37146616ac2d480af006a361c0cc85a5186a0b2c37186d10da628c4177810928a528c62d28c350c9a209cb5045f1ae860d84495859b0b4a30d42d38c392cfa17bc2f88a9505960a0c1a78a31146a30f4ba297472e9334742d88daaae8f16942d483faae8b19342f586e3034e066c3aa92db11ee209c9f694df2aa25ce48fc54df99ee317466e80c70286537ab3eca950b4a30d4371859b187a19345c5967d17d15d0eba1892b146e28cc36886d30c6a16ac2d48293032e02bc0d4945300695d0e1b0863527de0a42ba0d3a1015e44f2b9fc737088645aa522c0ff14895cf636485a50b4e1b0413387372e77110c30c57398f325cde13d93fe847f18ec11f82aaae6b10fc23e5191887e4642b99cf6920e6157c84057319ed241f42b09072ae5f3f5c82183bf1ed15cb6370911f0eaa2652b95cf4b0ec63cf296dd2db0ea95ca6180836a90970b7c42557278c2a185c046551f80b20154246951eae4b459c58e470980ee01cc284466d8cda1c242f457238c0e54caa51c0452945531e21a94c702015c8637c83a3237d5c7e02a805909d15c764e289c300695c6e58f81870a765c6c9ec89c327ad5c6e1d68b1ea44f489c05a559782ee44ea9e0c18727821b3436a9596abf7) (q (ReplayFast.packedGroup 6 0x2241b58395272d32a61608ca91b1d33960d68dda99530b041748dd31b5e18d4137826b05260b0467281a91951339616082651a72013c1378d510496109c01f86730c76051c9b69665055603340e58d0284670b046d78dd3084e00fc1748673015a169c2d582491a72013c67293fb272e08cc1b5972905ce0bfc6548d1f028e127ca2689df017a0232119c04f084e00fc160834f015a16942d3813902b6055c0a98d031952332c24f8be317ce2b5c5f582330642576469153fb8c76014cb404ce58582379c510c79305d30ba42cd93ef05ce0c0c1608a211b5e32a46f387990e5e15646e98427028e127ca7b811494430ba42cd93ef05fe5ce46c942e985d23394b9b8a2099cb33949cbc2c11b1d339617482c1272e1d8c0cd81ad0f321cbc2ac97371b5e374c672943519514e5e17482c10b361e64b9b8ddaa38b505c6484cd39bce36c42d88d2085d30ba42d380ad0b5609bc12482c10b4a16a46f38db11a4234ec2d88c310ba236fc0c28412941f4ffc68142e9858202b4364863b0b4a18d42d385a91bce36c46908d550b62287461a8c310cee47e46e5815f248e37348788d3b0ba2104c6df42c1815a16942d382730e621cb416082e9253e48ec220836b141e334c1818da30da61b040d590e10b31368e31a829699a71b043968635141e1d9c13980ad05d24a7c2d293fd2ebe458c39885eb0da6439c10a937d17c65a7c5f54c2d9b0635dc24f8c9c941f09cc05682e9253e0dac2d285a7247611049fe975f22c61cb43988301141e0a0c8e24a0f85d24ff4baf8273253e458c056836b06020bfc173872d0b4a169c91d844108361cc42d582491a42372c6aa944301a2375469d8cab028e5bea2f9c5f31a992836655943519cd22d6a1a8cd282f31b4c0bc45f1873e25ea174c2bd0e5a0b0431d86350d4211cc8da93970b52185439682c10c761b4413986350d4211cc8da91010b4e02b42d5824905520aac36486d30d8201ec8f381d701764baa160c72d0b4e02b42d5827304921b2431a86c10be2283c50982e905825c9c1b491e7283a0af48538290858318ec31a82c10556036435042e984e602b494f836b05ce17c42d38c29185a19842d2923b0882106c1748c251422283439687310b5609242f5863b0b3630bc6ea8d3b1b96368c15880d10556072c682814b289a364c45a8d209b471b6c9a942e9815a17c457b872d04e6368c044836b220a0ba45a44da38b4e02b42d5827304921694b32923a9a0f16942d38da28be31cb439885a7015a16ac13982490be2341a6d1c441286d341e31d82af05521b2436886d30d825be4586940728b206fc2a284df1b4517c639687310b4e02b42d5827304921b2431d86d10da61b0468386150be21a5c15581e303ba075c8f493fa8be31cb439886c90da21b4c3609407039e07042f893fa9a0f1cb439885a7015a16ac13982490d9218ec36886d30b4a1b0491d9247280e516468381c127f715146d1d6ff1bc5341e39687310be2501c220942303c2542a2f8c6c90da2073c0e384e285d30e7c6d1423f8e5a09cc36485a50b4e1b0491d8d07282502b62cd85f1047e02b49fd81ab1bb502b6a0885f1015a0ba42d285a906c60d94a909413050652fca0554138c7618d434f872d0d4150462f880ad047e0ba431d863527f632a46d7940b05061a743978dd3093e2e62a05c23f1b1d4fee05682e90c2a1cb415e80ad0be20104174863b0c6a1a8406f91b523c54fe662c8d7708a235fa8e2cdcb18d636c48e2937da83232aa2f8c2e9015a24ac2f851c588a22db28b2c365272d342e6698cd507823342056cd0b238a500c05681af27e902b605691c521ef18d414950a78da21b4c31a85ab0b520a4c0d480af032e4baa685c2e9057a43da48ac0e3272d0d1612b825b1a1502b636486c1068a1ce4a0e80ad072a1b04ac140ad85d21b2436083450e6e1ce434a8615283a011452086d3072a0c3c08c80ac868b0d140228a4105d218ec31a89150d3e4c2c13e93fa922b011452086c90c7618d436086150c2e1caca0a86a1011a479c988434585d235241a289149a931b2436087390d261cda48ac2e9047e352436486c1122a1cd434c93f89a93340c48ac6970d2636ea11fc2e90d92169c36085eb047e4df439c873509d61e5c853941308be5d1448a8d491852476447d87ab0ad10d16022843f14821b2436980e302ba023413091650689352617486c10bd61b2439c8915008a2904a08843f0d921b4c2d2910d068a0d24a2a81c72815245636485eb0d820ba439a86990b4a16ac6a4822f221a1b243698349068a07c40228a4128060a24b3e89149a931b242f586c105d21cd434c86d32e9a0e541874d259ac60f046a485d11a49358e69385d11ac559f636486d3069229042d585a92cfa03fc01a574d83e20c24a01574585d21b2436085eb26fa1cd4a09869921ee0ba436486c10bd64df439a94130d32429c39c955127ee4ffc1e0973d9a1616c46a354558b4e16a42688414a85734242d88d2ea82718ec31a85eb28260ba2853c2e90d921b042f5937d0e7218ec31a90a7087e504e15e869ea78f157c1e350a7a6fa169417486c90d8217ac39c863b0c6a429c34f931102aa0b0c1629194a14f08fc9be85a505d21b2436085eb0e6a1e5c612873909d6117c34c93c72826429c2b454138a76190436881f118c24fd42948538a78f) (ReplayFast.packedGroup 6 0x2bfc2d28afb122a17b4580879316061e5c57b86c904661b0439c84eb0b52476447d88fd0f561eb431883f921be09f4692843508250fe6056811712b229342d38aff0b4a2bec48a85ed16021b2411986c10e721e4c5818a0f0d3210fc1fc4a0f815a045c2d38aff0b4a2bec2f68b010d9208cc360873909d6476447b887d11f222dc31d86350d3e0ac46918ab9211a2b5a318c63b0c6a15a431883c692b3045c48a86c904661b0439c955104661b4c3608311015a16946df8afa922b02b408b8915127b166c5814915815a045c2d28afb1b1e476447c88b72afe085467280ad0b4a2bec11986d30d8250048628a4c904318d414842218c7618d448a86a0822f045c11082bd04661b242d285a70d825cfc39a480f8b4e16ac13182488bfb28d402b863b075a466451a4221901e09ec08b82b10b3616942fe8a7517d608845f145fd872a17f2407c1170b36174e15e879884430d4469141178b3617f411980ad0c761b4436985ab0b5246d44108d03044225642e982ab0172075c0e580bb03ba078c6dd9755006a041c407827b0f321cac34997271a02045c545480f823229d22e9c0ad0466169c86f8ca52eaa071c853435784665d2a110c5fd0b36208405686d30466340c2e98c3725d6203c110863b236a0d5c6af8ca9033e33ba407c5eb04661b243608d7328a1088636982331a06174c97580ad186e17ac61e86c90b4a1b04110893d1a7e097c39c95512e7a351c2149739143e19cc3cb92f103ea3092110c5eb04661b2436087392aa2067c2f585a51e4e283c6768ce919ee287c2148221101e201c45087b1056a17fa2e9c5eb046602b4364863b0b4a18d42d385a90d822a4c54785d3152a1ce434f843f07f2437c15582a90826072c69282e89a075c0449d493d8782033412e81f10466340c87d8d6108524bac49e85d326d94bae11980ad0da61b0461b8310a1f71b242f586c11ae7554439c4d0384665012654c233027a050c65c8c9901ee074c0ee80432ea130de31d91b50da21b4c2d385ab0b52437c18482ab055202ec0ee81d725d520862cd85fd104230dc1c88b54986f35cc3648c3704661b04410873905920d446af8ca923b223dc41393ed2aa23582654c5a5195130f61198c3c986f17ac6b9409f808616ac2d4809f01f200d24acc63b055232946d0482185ce17f44108d0287f3169431a85a9052606bc1fc9748904308cc1a88d6d04660d4469f85eb0b3643ec36486c10f321ce433983510b360b2411985a52aa235849fd86e51042565461b4821885209741a882c9256a211c1e280cd056e208443189590bfd4fee5f58be312b347644ac93eca1f708cc6b981fd1b76374e3cb97369ae70b9c2fe8d0386a218ec8da8233015a18d46af8d6b283a329414982ab008207748534ccb83ba041a654c3ad169d32962d385ab1927099c12445fd9ae6324c6528cbd046635742fe81d3038e077466c940319e631fc04b8299018234ac05a87cd101232a498592e91a2132a636986c12e020c34187827f286532961198d5d015a18d42d385ab063e34ac87d8248992708cc1a88d5c8bfb015402b85fc9887198433d4c31996a332c2e88cc092bb1b4cb8086c12e8117f665e831f1a5517be044808b06d513d627a8db485d30ba467c44f59b92174469942e999d6174468142d19952379a119d74704650b0632686db29fa4762119c2d104660bfc9f7423385a20ba4160834f015a18ec2d286350bde2bec119810906024e5c547826f05921a743c98c370dbe257417742339ba61cbc6e980ad0b4a17bc57d85a71862287c51082c1233a5144168823305d219cc5f1827b184a30b464984f518863294250849b1b9e1d8c61b92bb0bfe23dc460929d100e0b242fe44f5893e13d465392f103ea069c6484c93985a32846d481471b564bc40fa81a719ed30b6214842f1b5117f62fe8c9328f234d424f8c948bfb3454a3c8d2e8bdf374c11980ad144250ac1688c2d272e17bc24c85d108460ba433985fca72f055cb9445fd8b4e02b4510942b058246745f3872f0bfa4fec45f8d151022081c11b4c2da72e08cc0568a21285630b424c85d10b4e0b0431a82e90c7609bc34e8be70846013c8ce945105a21cbc9fd8ca12e9206bc0cd81a729bd4e5e11982d11b7f06b4ba44c2d8c7618d416082e904de1a740458233015a2884a1582d10b4e16a439785ef082a0c0488994229443169c2d593de8bdf0ba41688dd30e5e510c11986730b4e013c12985ef17ce4fec13d8ca11b5230a421781472e9217f445081a700de07d49ff45ef85d2374c3cb8dd3015a0b0417482d10e5e08cc51085ef04a60d3c31d8635185a142cba4819b034e4ffc6208089011610cc1b5869f05ce0e341588dbf16922bdc617839f1a4536fea32944314125b3c6514c418b4e16a42094c2d8a725d2224ec4131b4912666d285b11a2d0b4616086c90d8236fc3998233185a51049cb82e90f2636fc1198673015a16942d38d77085231046888d8304b216c424c849d18622bec61b85ff0eae1bf446088f711e2201c94e82d10592087a9fdc5b11927346c24f8c92a72f16945f194671aed30b65cc8dbf1859374e6df82c123f136fe397815f04660ba416080ad0d9218ec31a85a70b5616a434d869d248e09bc0728249293e00648e3803529ca28ac654cd3b0ba236fa119c2c11bce1cbc0568ca90466))))) (q (q (q (ReplayFast.packedGroup 6 0x516c05f8c81053651aa49eccdd0ad23174a6e88308ad33374076893d141e20c43eb895919ee050c08782e727de34542b48c3704aa09646a38d071b5d15a650785a70b52106c2b487311b5e108c24e456981be01046d48c2d0ad210846d781531b4a09cc874493d809e24f45108d2e986f35dc61b82831a8d30de67b814319ba00ec06687b50f9a35cc01d8cf7028603343da87fb0082042436886d30b5616a4029809b006a041c0ef8dad03ee15746d8872f1b51283e01d8c371a5e013c50f8c431a8e093c5078cf70286369c6548d0326d935ce97a8c80995332a46d84a0f9062287c6e08a0f28b63374630c18f1b55310e6218c8118c231740488831143e5022630cc43190230dc6978a1f009e340c01d827f1a2a09346bb819719ba025c0d18cf7028653ca48ac0ed1229310e62182831aed310e01d8c371a5e287c6308d15049a340c0278c431aee537c6a8c19b1b55318602988311b8201149f7827f05ce3174999945b027633745228cbe988735dc0d38daa943f369c06580cf143d30de6818da7186e03440628d470536320261bcc3714420ce465f813b127a0c5c01d915f0fce51ba61bcc370fce1f3c6218d47053602dc6404c438b4a095468a910d05fe35da61ec31728dd20c63f18831186f30f451048318fc6042401d8d2f009e318461b8cbf027620c46a887b11886369c0658dbf18b9310e61b8cbf01d6310c3f1843f086635cc6d44dbf8da603440678d4719ee09bc13f81a302b6439a00ad3810ba200542024c43986e32fc3f180eb0d921b4c36785a70d82310c6d49423241e35cea438da4988730dc65f87e302be23642568c431b5a35762b985089aa332fc2d385a9083615a43988daf0846369420a8d25895a23622b4c41b0d921b4c36785a70d8236a421094230ad1340e6818da6986f30dc6cc8d251a8e354462e8d4328d135466928d4704de054c63081090da609fc14190e69a871f2ca554d25986e366431d82b103ba0aaa681c42b289e1cc46d44c37873a18ec61b82a8995319dc3968dae986f0e74364863b186e02b43c481df055d30de6d8826f073a054c6308d2f009e204c01d85a70e5a30dc6d7836b0e5e094c6d481470f6232a46d38ce5220a36942e8823b074a2c72672c5a70b525422654c6d30d82033c0658cf718ba09fc8704c619a5e3184418c253106236ba630c317102624aca748d14988712b42d385a9096612ec6d496c51b4930f619c831728de32fa581c04f04a61ec249ec04f009a34bc19c8cbe90631cb46d84117906224f40a4813f19ee32fc02a80f7038a045a49ec93d1606310c128804f187a09fc62e80390f621e9c6e08811046a00340534c3d809e3454a288207246d2c0e6218831008609440278641063e0c6c65f8d9900aa03dc89e8b0303ba074c0518cf71902337413f8149187a4bd4a289292988716942d3841b1b6224dc20d8daf289e30b40728699291930f6060946890630d3c5498831063e32fc6508d1505d60514a21804f127a36c4a268c378b4a169c20d8c37126e36ba61bc41b185a108c54ad4551b492a4e36986c104fa0c3c9854831994205141288d15040e0bac11a881110620d7251ac0eb242124f6128893d1a2a081c51a8d4715262a5467b8811160608d254aca9319ee2a5464080bf141d2c0e18f831b197e071c6cc4a95952633dc418893d1a2a018c128829f1b320c6c1ae8d7705d6067c6504a93877a0304a348d98927b24f46a38a35819a032450fccf7141f31744acc1a31aed24f613e8d76926f09c434a8618922b050c08746b38782351a2b4d20f1b490fe6128831f04690d5e06080cd18f108ce8ef8d5c822f010c35940ad822e0e7431d958f022e0d5c48a85f1073a0fe411980ad0c76169c1cf8a5706a235742b482a9055a34fc86f83bf214e07146774915822e0e74369911a87f3045c1ce80ad0c76169c1fc90df055244141ab8117073e15a62d28b4f0b362d5436d864d0b4e2c7415882bd16a617b4330913687f308cc36986c106225c0408b839d015a18ec2b48057101e0fe4156456984661b4c36083112e02045c1ce863b055e014c1fcc119126d0d5e2b4859b07f20af41ab4569815a166c1fc85690d2a1e6413d8ad68ad302b448a43f9815a169c57f85a515f6045c11983f9127a25642f68b010ad21e4c58145698c7618d449e80ad0b4e2bfc2d28afb0466045c4ac85ed16021a7c22f83f90d921b048ec88fb0f561ce46e984eb15ee283c69f83bd0ad1283e0568233022e24f44ac83f91ba62bdc36486c10e7213ac2d28afb0b4e18ec8ec88fb0f5618d457f85ed16021a7c22f83bf0ad125666b583bb1aa124f608b839d015a18ec65282a887f308cc08b839d015a1b2431d86c10552329439a4117815a045c1fc89158d82169457d82330d921cdcaa88db115720fb456b43f9815a169c08b8aff0b4a2bec1fc85eb0b362c0c32691d911f2229c48a82b10d2a310c58049158c6a02b42d2811715f6166c58183f90bd624548ec88f9116e55fc10a82930466350a48ac3f9015a045c49e85eb015a169c57f85a515f61b6cb4f821510420ac434a8b010c6319849a943f9815a169c08b8aff0b4a2bec48a85ed16021e5c3c98af707f202b408b8b030b4a2bec32686db0eaa23f43d688fb0f561b2411986c10b4e2bfc39c84eb0bda2c0431882bd18c10fe605681170b4e) (ReplayFast.packedGroup 6 0x3144a238cbf18d2339462f85d100a6045c364863b0da616942d394d904fa313c2d8805b142a0a7c89e8c5b07122c740ef812f0f12340c57c405b8036031c1ab80c1188a0a6c6288c4f040e045ca238cbf18d2311c0768ce518be0f3c02d803f011e005c43494948037033c00d8357050635fa50bc4b30245006e1ab827f0182045c36486c1197e006c6458c750b62339450b8caf00ae203c14c8317198232a439c4cc1990e320c0f8811718e24d0c63793db03c932be060801b19ca320c08b8357197e322c13f8c750b62019c0328c770ba217ec46088072a6d285e060801b19ca320c08b8357197e322c2d2827f18ea16c402080bd0b4e10fc6578c7111ba31dc2e88a17230e4c4463d831f15f132be21f81170182006c6728c8306ae32fc64585a504fe31d42d88041017a169c02a8155011a098c63b85d1177d304e033806510aa17ea46ec057101e461c988401b8036014c020809b02e244f224cc11707c612642e8942a8037014c020809b227a0d5c14d8cbf04fe016c36486d30b4e006c14f88dd1a5a339465781df18264efc6848d171a2602b42e88d50995f03a408b86410da21b4c2d38caf020e32cc65a8cc1186206ac10383cf27022c742978d071025304e696809b06ae014c020913d03be04c424e86c9277e02b436986c10da2151408b85b1053616942d382831b1634ac6bd91970ba2304a696c357197e0a0c6c74d07822e00fc2d285a7040e16c43cf8167182532fe2208cbe996f0f3c200401b86ae026c0298041227a1b44369811f020e0a7c65b80e906ae0a6c0298063017a50a409084ad093a006c190831f1b36357ca43826f02ae46446cf401b81d234b4698831d290e349c69a826f003532de1ab829f0352014c14d827f00ca1fa440c8cb71a5609fc0208065017a0c8418f8d131abe081c1378d0702ae08dc0468da1086617446cd4cb7903234aca748d1098a748d40904357819a1b44369835718a6014c04d8041227a32dc08f8d4f033206ac0834cb7996e353c0d7911103ba3512793c0c7265a4b4c43a4de7883e457a6e9c42322bd36fea1d827f233936c6a7a87b09b5f369465494249b5b03b43db4da98b4a169c6d44dab84e6458a6d4cd490c3115a602a85689b4f0f046b34c53819a031c6294cc5829604f46624da580a2013c6984d998292359a6bbd1ab25e935ce14f8232926f16942d389369ac30b9c8894d5187422c726a3c321053e33d2697c27322013456184941c9a070e940564cf78d921b0439c4cdd82765a6a664c8190fa132fe2d285a70d2e45aa654c3391441328624184a8822f5d1c08b4c819bce5d3c6e5457b8af6372a630d10927d131766648c5d095e12cc6604c5d9b6e12ec6624c4380aa03fc04e4c2d82461fac54ac89309f5287e06394b2941f1b24368898f80aa0164272493d81e2048a3f6c05325451ace34c93668ad303dc89e4117822e36aa04fc053013d12762d385a92e21045e08b8ca1035a35da187cdc128b5045e08b85691ac2042412d82571a8e2a4c68a4117893a15a46b08145022e32fc07586b318ba1fb40878a1f061d1fb62b48d6105d6283c68a46b3822e32fc075804d093a369c2b48d61028a042401d80cb061e043c17382eb1a2a2a4ca0e8d471b5e513ca1e430f81d601346d385691ac2051401d85a70b521f543ed87e122be106ca27841f1b4a10542568125062e0c7c6528d2e822f15a46b087ed0fb6045c68a9485127a337204ec5ab0b52010404e4117893a369c08b86b30ad235840a2898f19021fb43ed81090da61b0454a82e7061e043c0768d5119b92a562b481091526351c0258d61028a00eca0e943d1b5d263e24e8da7022e1fb43ed86b300aa15a46b081450076169454a8d47131e34540228a4519ba03b408782e7221a50746bb8d2f1b5e0a245818c5d1b8230da4c7c7ed0fb612746d381170d6615a46b0814500760bac08780070022263a54ac5691ac204245498d15290a074466e41178ad2358406880c51a8e320408b8a948fdb127450f87ec952b0a6c69747ed893a369c35985691ac2051401d86c90d82457c0288da50fda10d421b87388fdb00ec24e8da70d6615a46b0814522be01446208da48d67106c215841f152a36a224ec5691ac2051408486d30d8230b466e80ed093a0b9c188810f15261f546a387c90d6658d464046b38ad2042436986c1093a0c445498d471ac20f041dd947b19ed12762b48d610fda33dc35987ed19ee15a46b08c43093a3202621c3bd053e366224ec7ed19ee30b466e80ed0ad235840a2849d021e25663ea87c91063030497a47ed985a337407685691ac2051424e810f0faa1fb431d8959022e34bc40793111062514c64081c9026a0ed404b816b237236b24accc2d19ba03b42b48d61028a127408787db0f86351c4ac8c3718b9283e1448d76893b30b466e85691ac2283c0a28109007616942d385ab0b520bac68a8d77152608bca0e82891a8e022c6d78c5d0192516c3e09351093930b66168c6119ed30b62b48d61077a0f046cc8d470532045c6974a0f8b4a169c125825f04b636bc6a386970882186249ecd511aed20c62c78db08ad335dc6a88569127a33dc4188cdd01da283c3eb8c43021d15a64188dc119ba15a462e8c37185a351a621c147293636a261bc0c928b530b649e8cf705ce056c66e856918ba20c46e0826f06d6)) (q (ReplayFast.packedGroup 6 0x253c00c91670eee286450a4a398a7e5c1cb304a258bd617b49a48a249467013466e4a298e06181c3994a1d8746553a50cc39d22dd277e2a191ba939b112492549c9809a48924e1d215135926fe71b905908a241da4d6c9511459266e35888cc9307118c9e4497b8b3a46b2322d2151431170e322864d0c92170c50c49638c921d6249dc65124611e0e2b5857f0f05007649d801c92b71b74af1493b8e02543c9df96e30f1614ec4d189ad13924a044c1493389da22522f8cf4f2bae3a4200ec95113be24cc49d8a3900f601e4022804700fa01fc00e91950dd24a0a00ed2150be200744ad45f1a42a28cc9a788f1218623e44368649008201141a885f11a460ac4147839112f6266c89196ef07da5b622f8d5af0be1007600e96ef133500762f59349003924ce4ef896304f624cc90a879893533ca47b34933873224ca4b1c9df003e2874023839520220fb44cd47ed8dba585a1c5c38b23a1196604880bf2635007e374865b0b85006600c87ed1346023200cc3b30fda023400f853b210e006409a8659137e26a42099121139a258c4d649bf8a7613fc32c49b98dc247ca4d9c7932a9526a69a482470e620d0a4b1c53f13651966389813509c6582436a95de803b28cc2f68a2880331fb404689830fda023400c949f1372270c4d4801f2ac614ec84389cd0cb2007400f8047137e27244b185c12e39258e36e8a47229a23dcb0982c72c460e844b149c38a76421c4d689a90a8627324dcc7ed011a26a43f6808d153a007c20a8047090626fc4dc83ed0dc248544e186190bda412c25791f2953b007cab14a478c921d4a376c3a1229d1966376865892a30e6c499c65d28bd1fb629d90870fda274248bc05700aa1b54365834c91bb015c029863f055d1fb629d87ed07664f644d5854302ee26ba3f6c05900ae015429d871309d21b541d9834c88db11b4a7647dd81b25bd20c0c18105c6454a27ac039009650c224cc7dd290911f606294e686af193c9da40118022006c1ab847d035e33ca23ec01b19fd0d5e00881a50346361a02dc0410b5616a43f64011803618d402d80c9002233b46a781a70529004627a847d06ae016c05f801b00220c5c40788dd196231cc6a38cea802311f402d80bf0036045c008829b18e631c4643857b093231ba2bdc49f2651004627a8cbf08fa023c24e83570036018c0338065022e15ec46e8cfd19d60ba467c83cf096a1014a6288670022520a46eccbf23f21b2431d86990b3651649df87988af713d465f847d011e127402d80bf00361b2436985a7196231c461881cb069a073462e8ade811f1b24368808f09c913d623e805b019202fc065801b19f632146a5829b1a66370c66186c90c761b4436981cb1b3a0d340e681bf0642371c2718789071212cc54e83a1015911f623e805b019603246a580bf190a0a6c6998053003633ec6618357017a1b2431d86d10da6169c360857b00fe110c21a84f511ba072c48d8d9d069a07342a283210e5e371c274878323722ba246ec05b019603246a580bf190a0a6c6998cc3022e16942d38d6526220c7c57c8ab507da2b4a2bdc29b1a66014c0ae8cc3022e16942d385a9082615ec8c3808d1aca4c441348271063e34646e484f50b622be22bdcdb519861b2431d86d128b2371c27484bb135111f61ab805b019202fc21f857b08fa31e4672815d0d921b440e68c4688fb016c05f80bd06ae15ec23e843f188112660d08c8888fb237424c847d053631fc0d38c8888fb32fc21f847d148e245a24cc8dd197e4c444078c310932312448bcc8b1906174463b4499901e1b4c2d280452e02245c24c8d63125a0d444a749178da65c0402180451a7250046b5831f122d237665f843f0da616942d388dd188a4c445b78c49008a010c50a970112a224cca008c4b822e0f8c2d8942b27ee0c7c6594c4980a632fc21f86c90d822f7c39a869926a9311e274850896df4c4408b85a50b4e31c46458c7718f60c7c4a98af912a216c45ef826918e9237608b85a50b4e0a6c46e8c8b008a2dba622c43f08fa1a645238c8c96df28542d88c74948f18d402991c7230d15ee21f835700b6032400d80bd19da11f434c8d0486af016c00d83570af6162c2be8cfe8af7032c00d8cfb0b1a372a1abc05b0196006c36486d106ae13942718ce50af633ea1abc05b0036291c1ab8c4516de32c42c28cc6988b33f42c28dce96df156406480bf0036018c03381170b4a169c6228c7319da33e465f829b079e12d4174840516de300442f83ed111213da622c58f0b0a377a1abc05b0196006c1ab4a4780b6032c00d849d06af07f467d408f8866508a02dcc65003631340d38c588037019c08b80c701820d5c00d9447188a32fc14d8c6918a2339462f83cf0ba2016c6248caf189603c40478a47080a4dcca144a4799ca317c25684bb096a319c6318573087e4e6a047c01b018e016c6248067288e030462283570536314465f8c6919ca317c2e8808f022e0f3c02980bd0da6169c3608c4718b612d4631843f230e2a4c62a83112622313c175831f148d32be08b8ce518be0f3c04f81d9188e319c25d8c5ba84e236202dc0c700360d5ca238cbf18d20304622829b18a2339462f85d1011e014c522805a811f045c2d285a7008a28542d88c4e80b7016c02185690036031c06080bb1889016e063801b18960d5c0608c450536) (q (ReplayFast.packedGroup 6 0x5c0c13d854713ca152c4fe45478a6638948878547134d05e636e803f007605e4650887d23a105e636e92bb11ee21f443884811246244c4f289270e0a0e340bc4923ac0227fc491496b8dba474401e803b234525a64b589690a6613fc2a394b71c49474647b92ba9c4b00fc712900c8653194419491d0938f48444e35215807200fc224864b24a646da908c795241b197492752098a6e24b28f9c473058a1a8a100c7012a1d07fe0ff82010119478e3c79682a3bf03f4acd45478e0a151a8e8c039007e4b428e3c03d0076591a8dec65d0ed9389601c803f007638940d48eb0a377121451c51b7890a21c28d1c87d104e21c435c82f09bcb19348ec8de5234546b61168f82865321b419451ab8dba1214438887f10da00e401f865125a1468e01e803f0db616da48dc0f102d1007600e891a8ad300742b45191803a4642522c01d148917f600e85fca3330074bb050a7803a429a11fc01d047d175600e85d4a32f0074b935195803a56628c7c01d2a91461e00e94e4909700744255177803a4aa28aec01d24f9456e00e93d6a28300748a042df803a0b7a8a1c01d2c8144f600e957a86e700741b95137803a4572898c01d2aed448600e957ca23700748db5117803a463a888c01d2a31442600e9186a18f007486350d1803a4342490c01d1241060e00e8182a20300748a150fb803a4bba248c01d0921289e00e8a26a1eb007490650f1803a4822082c01d020943a600e91e2995b00746564bdf803a2f7a467c01d119d439e00e913c91eb007447a50e1803a43c2862c01d21e942e600e90e8806b007401a408d803a02326fdc4511bf505e600e81791a951c2e3a5870aa11b007421f9176a09704fc0904fed811608ac1fe4f798dc2456a709c64b2bfd31fe0288c7e927f10ac49f495d872a25726f4c03d2df5379e2ac96fe9baf14fcb604d2b8db634aa620c05118812896aa88a2488fb012c23e4da9888236a26e4c64d2e11371e36f8ccc9b6b1b84b704db18c9e5a9a6d0c64f2765367636e927e9b37193cad34d6f8a8249a22e1c13b0b8532de20e8cb6871f1bac1c74415886a10526b2c24d29d1358e1d893c09abf1bacac14d518dd64a226a5c6eb24f1351e37593a09a8b1bac9d6430d8dd60c32696c6eb266934ae3a092949a471d149534d17872a48b2689c6eb21c1341e31c962c9a07194caa34a6182ee298266ec3952b69333eafb8de899870e8cac24cc18f2e556a657c01d088609c45ef4c8baaae157c8d545c381d6043a007c4512a4a1f040548005001e170a1ecc3d9297d321e2dd8c858bba483a63fc0cf1bcd26ce22889b298f704ec07584bb10ca50e249fc55b127d31e67a483bd1fcd31de3d490a118eb0b2c9a6862106e931c637b965a98df1b9c898476d8dce1db2634c3ed2099319e35e86c309c9317e86a93b7223d315686f8c498c0e466a188c6eb0621311e00e946c988b12eca594c4188460c4a618c0391b612dbe0608d7690cb1f3c432953095f30f3c20e83f295d300e406587b295a709ac18193d126ed2a76212803f019e05243d84a2d88761c741fa83d9060d28960ac843b0a121c74a6d8307091e0fd2511c0c7019e38ba50dc363260d2866383873893e71c4c09a84e49387007436587332a1a09cc93846b3887e1aca4d9c0c710e926b6212842d2095268e01d80391be126564c98f4d07763cea4c9c3c11fd90c4e01e92d685b31bac16c831292eb050409144ab88c62c621c7c38f2171129625586ab094925c641f9175228e23f428a89578c3e1d624aac01d011a461c138873492a3007407290d1230e1cd24a7c19f032607924a2c6530c1e0cea49fc147096613ec66788d89273007402a8dd6816f031405b441589a204040188414926b0c74a3746558dba468cac845c3807e11442129244871718cc14b432991f21d6203fc19b1fad01f617583ca80f71b9c3ca921e80f335bc0fb40478caa1b9c3c98766808b199cb914043859225ea020c8cd006f445cb2b401f920e229cb3a401d934600740218037008a011c00f82e7237a4854942838b12a224fc0208957145a286c4ba86f92b0e198c32382cf120e241448588b7114e20bc3d683952b720c2c4ca82b1069e4abc88f867d07920c9c19485f708ce04f4b7d4041803e0e2c90a91bd0dd6268c00e86dd0b8601044b8956912a9010600f801d237a0e2c49f8047250a268cb6988f12122561c4a7839500860114adc830b05620d3c691401f926a007c90a8041135a254400e807d00f601e403f8019127226ccb6d4939920e240c45b87a90c8e268c512972c808324d400f807b00fa0dac4e18993120e241448188b7104e20bc4a28939003a1be4323866313461b842ce87430082011402382c906a25c84b5a82ef093604347bc85b31c264d5c064948a93270074ac3894592a2255a49ac9a3003e1b8400e864d23b223c48489215132624d4ac38944926b268c00e893512aa1be41d182c92b0a5954955971b13e5264e478909111f2229c32689a3003a01ec03c807d00fe00648b38a1914464d242f596ef1325286600e807d00f601e403f801922ce198cb6d839d074245bcac48b1c942b198c33d49b3874256244ba493992a224e2496c655136519163b1857f0f31007e322801f1259191600f8645142a254450d4a15803a198c03d807900fa01fc9a7864911f223c445390912b0e) (ReplayFast.packedGroup 6 0x518e0489556a8bf05140a1813b1d8151564ac8914a8a304f49ab4df580a637d279dc0bd1bd6014c0464f2f9e0a38444d98fc49e573cec7a88f2b1dfa3d7c0a2911c9c930c7c1ae4e0d9c1a41dc211905c9c1b10b420f90669bff11ac2338b5c9bdb37b406380cf1c1937b66ff80cb1e5d37ae6f68e49019603146f54e499c0202fc7244ded818e033c0608dec802b108c00a52838e0e4a0a71cc0b51c7139fe0a4813d1cfd4bde7e9855f1f9944e602980d30119391e97b8e471ca51a0689c95128cff1a0430d867ea89b3ec479983bd1f81511e15892048bd319bc2f454439fe60f047af5437828650daa1ec0c31c9150e602c8431011941ee073808ca0e341c42b0907aa217054c19c81369c7f012c71f412581d6049208ac14322160452a1bc14702763b0a741c13d02963a0a6a2c74b1a8a4e3c09b4dd380a2374aa19c0ff026d42b63eb8a9c9b5b196c1f7c6e9215900260a1932d1b5a1f6c004885907dd50c6026803b0f4e34963f08d250a11254e33987988c7b174418f89528c6f1d2c31e86370e921e64395869ea8572d041cf8aeea23b109488e5427886a1422a11d5590fa632da7cac0cb0f4e3e463e494aa85fb1bac17e86d69e5701440278f2a9f1b3e447c6825d049e3e527c6cf911f1a094c7d74f9184a2097c12d8f9095f34d7457c535382aa461a7fcd187088649727f8c1d509bd3eb67d68ff10cee3fe28aac48522a93c8e9a98f22a833157c7174013a386127c00580132401505e20f8c7aa82b41cc71a845120ad504612b825b1eed003e212800ea81709c485c5409a23e2174987540587823f82a00c6232c414ffe21c847ea29313fc8a453fb8c96229c43684532d0e19e2388c6eb0b4e1c449d553f782b6038c62342f98dd60be29edc6f70a821dd28c8c05323214f5e20f94a4a7a303c42158c2ca79b097c01d814526a14f26aac87d308050056408885f00294f0e06f93c1887211da9dbc5bd292e0f6436b53b58ac2586a9d9c41d079e524c20187c790d21f1a9d7c0e50d2e518a9d6c29d087a16f4a4c85e2a74303aca14536d82ba14229b4c7412c7531c616586df18e14d8e33795a0a18313b4b5d854121814d561088248a6a73c6c2af8efc8ecb18d43b24a4d85960b3c5264adf8df21bd437b8adea6870b2c9a14e8d967214f45a04df581ae02326f8ce8d1bea033c6f84e8d8196031c746534d80aa015c1a1534385922a8299ac05704ce0232999d0112bc24072750c4eb1d414c6e86096daa5df198c37b922a951f1b843728a8ea0ff41fc83a52eb8dc216d296bc29b1f394b4e2598c2ca59b2c7c255c4ab16094b267828f1b1e4b19dc79252af8e0a4aba836c55f0aba41b2961c1d103614abeb068732a55318ccac74e07807e00f401c8e06864f1be419352a78afa5a42630d1b918c1379e018803305c931866308de718214a8e2d8842925e12aa655482c914ad1aae30f86ab0a1d4a563bc91472cc14a4e36f870ea5131214a9f52838dd60d8439a527f85960dd28cac44b232923ce2b388f30eb149f6a7f93d2a4f31c04b71408181020daa938c64b08c61a02934c48508920fb496a96c723e222e42ad886f08a547c61f691f125a949861d186f9059e330c98688f10eb1496e37282cb2b75494e77884511bf9493e6fb84511d6d49167028f5108a23d7a91bc173036148d632893af23fd48c60f581ef03f204da01bc0372d7548b6607917916f9428e1d0912b214648ba912c0390192457a90fc141084212d427d4c2d828230b2908c0cb10e9226629a927a8c47189c3118898a40352442289368a38f03c40b551a38b4a1ba436b51558ef214fc93050a58ef214fcb14508f8a7e1de43ba8777228e4b2219dc65b067538ae169830c994300ec0a180cd0f4d314e12793630f9a02d4005800d18a52bf60ac94a0942f03c450b48ad817e57ea3bcc53f12121de43ba483f8e06180c37487348ef31bdc37c853f12125b6c57e88ad0ef22f1441f8ac717464d24123813507660d0c396904295fb242447d853f214927f62199514915b2bf44fe89090a7e22b46504afd9c5627f429f89090ef222b457e4e2b93fa14fc484877913222f1a4fec92d107f27f441f8e2a93fb27f429f89092db62e5235cc6b906ed38ae29f89092db623ec715908f0eea1ddc353861b0eaa32845e5508f8a7e24244564e2b8a7e24243bb890911f614fc30d8e2b25861dd2715c53f12121de45e349fd8ab2142c4fe85389943264456449fd93fa20fe41f804693fb242441f88fb1c56423c29f96db090a1ddc45686270a1e27f4b838ca0a11f14fcb6d8bca9c67047c2614e2bad5e186c3ae483f8a7e2424b6d883f1c5638cc97d8b1e9c5714fc4848779107e4bec4568e331c562c72719c5590a160e4c29c4e2b93222a62650c047163d27f62ac850b0a7245540238ac68ef319943bc49e59cce522494384de938f11249e691da934314ec84389a0934f110423f49a18a7e2f2429f8559237227441d981352116091c33792cd081e0b7c05d82ae8f4b013c3d28d649303176c86f496b8e2e477a4b4d2012051249e36f91c686534f0c3994179938e05e4194898092471b748db925b2cad244e6fe8e33096a38aa438c43908f1152e135836a8a8f0e84895890321421ea43ab86ad211d05e64d089c712d61b7401f803b02f24aec47b887d094a21c465084eb12d2)))) (q (q (ReplayFast.packedGroup 6 0x110c28447ed8fda26aa7f0c0c501a2395a713c19903cd177e71385de9f93036423c4f519c0a11447a84e37a0b2114471b4faf8afa11d2742c143027a3a127d6c15f0a113eae06080c71bdd3e6e23496729f0719647374f7d8ce21e12292d43d299e14948274f2d9e5a3f6a7b7c3bd1f61382e7058f929e573cac7024f6d8d821b4c36890f49df73bec76a86771de13cb67c985d11f95391e7238f7c8f4b081c3d24c538186314a781c2511f353bb637392c09d971cd407e83069d9314e471c4ebb9cee4c5471a495581ba255275bce111c6e19dc7174e9f9d363aec33b8eb69d3319c4ab54e7f82b253241fe926d0062468c17d811c9c7338e48394e538dce38fe1cc91de9c733f5c33b908280171c04005950e9c17013c6f98e111f8a3ec478282512239381e06b89549a8b3a4c1e08e9e9353183404649699eda3cca3bece3925ed1bc67818e9928aa394a1c2c51b0a710a1e0268eec83730eec796402981ee1bc2005c717277e002c0dc802902b206443c0877d0f1e43340ce872b26ca461caaf8afd1b5a19cca47878b0e5e154c1c28539050e09fc70381e51ef64ecc14d89a91d92118c4b48b60870b1df43c0872b0f1e4d948668159230e557c39087170e5e1d2c2a98287290650844b5910321be4d54186428782b21e3c384872f0e9603dc88986f112ba351495983df28d900a638b93bf0ce61e3c866948f0f161c8438b872f0e5606e400587810efa1d2c71f8dad0052062c3a58e3f050d00a61c2874b1c7e36b401482878aa614e47368e0704fe39fa014c74b1c7e36b49b280af034a0734014830b04fe0ab2014c553039a07243a582ad28b209fc14394210c8600a422791c9062e382c73fd3b3201a40a42d88f829c7f4a1c713c3d72631382e7778fa92b4a3ad20dcc1b92d6d15d60bb85388373002c2ba87810ef61df49b2872b0e5e1e2c0dc85a70da643fca3b940d2b1e43f40ac908d1c1506e62ba90cd0ce6523c2ba81b902b21cac9b290cd230e557c390874b12d61e043bd878b0e5e1df40058e0b9c4e154c29c81b703aa07648818f6f1c160aba713d55f0efa1dec3c081c92206073415694591c17437ca4f830c837315d43c5800b1c4e06ec0e181b89c0f3f847ae400b8f1e19cc00590cd0e56381ca478283035e28da703c78f00161b24703859b2aa2190436885a50d821d2c33990cd26ca0e542948e012e6a14e46ed8dc52e924eca703c00b2aa21b2436885a50d821d2c2ba93650e5e381c1ca819f035a444c70080112842331c69b8d1d1bb6514467f4e078aea002c2cd8e0703aa072471381b29c0f15d439793650f02002caa886c90c761b442d286c10e9650841ca8e012b1e00443978e07031a066c6398d371a3a4d5c6ed4e078c760abc36886d3020e02ec87349ad809a38fa292d43d208e533a1ebc43b2b39002e3c7800a851700fc01c8e0a80170a2c0cb871700164efa142c41f085a3f22050c1552865002e14581930f161cbc39590cd0ce61e043be97350e960f5c6d6818d03aa31cc9b281d9055a0abc13e82850142190c73f8525089e422429c80331ef6092418b8e07135a4ecc005804d1d950a2e338871705161e049df4e3987823eb471c8fee851719cc866828b291e068c395878b0e5e5ab42a982831edd3e267d58ccf077e3fa27b7c5391cdb3e24a3d428b8ce20a2a71cc55f28790a2e145871725210a2e3c5828b1c4f154c29c4e239c46389c7b782591f5d0a2e8668673291e1e0439594c51b5a1c8438b872f0e960a2c1ca896b03664db420d92510aa607240e68f7b055a0a14321945900521b5ca4f83171c0e4ecc765804d001604ec09f8e9c9c0f38b432c8e6c8017381c6ff93b322be1ed476587e70f9a51bc090800b1c710a2e6d693650516533429083df005e0e54a5c54cd85f238027c4cccf1f123fbaa3dd47b1eb95316395874b07af10ec94383f506760f5c14554a584e237d27facff51e8152867f08f40a93f098c9aa549584d24ce48869306a80b0a1c32153b3ace22ed287fc635052943e6a028f409d1718e414a4e7fa4a243e2639ce7f1d150ba608b82e918e633ec67c93b3189943e63a595bf2abe43e487f43ff8cc60ffaa46c463155551b61468642a8bf18e414950478852108c8234fe1a8be3f8282dc0b103653e267d586771f113ea67f08ea305d63e027c6c1b3050606d27b8ce991f520bac7b84df3807600fc01c8df29c0352e499c8f8c9bdb37b4700504fa0b61074827545f877a3ffa71fc0511c7d3a2ea2f8e7d027e3a2a7f5d66f14c93e261df83c11fd5388e713946c9c17388c7054ded819a37b2700cded01a2032470049ad883e26b27bdcf7b04ae097c7c44ecb9dd63bdc2d88ecaa39316a48e44ecd819e013409e94e729993b26766948d1d9250f40a48ed89d9300fc01e8ec8a91b04f4a1e803f007a3dfaa41c3b9055151ee79886771ecd3fd67fa8fe0a87b033c0fb87fb0ffa1ed463f89ac9d9b01347664e47819a391a7becf7d1c8d39fe0a18e7e9efb0344a1e4e2784ba095412d85e11ef9388e71386771c4551b62f08f749f1b16ac36b45e18bc23e327bac25704be3dd27fac3c11f693b36028804f1d993dee7bd82591fe951a6403821e9c7b013471e546780ae098c0464e418096390283fc463130941b6836907e9fe33fc42724e3d809638f2a24c03b28913fce7f983bd2075) (q (ReplayFast.packedGroup 6 0x1704b68873529365a44512816320b538e65d98bcf16ce3de45e14e07985e304436e848516fe19443aa88f710fa128c1f18c2b87da17046124c2186ce023217cc705128a170417c8e2296f71994b8248ed8e0a14043a6848d0aa258cc0bb8529035e0f5c2e0945f12d2475c47684e905f2572c9c987210c112d163018dac95e704d4703484b8722212c39087990ec6440a425c17109d60e6c6f98475091a1d34285963302ee15440d781a72276547c0be8ded0896517c10a8bcd172a38e45a28c2b16f64984b858af318421ba44254e3988ea3c8c58f83a117961b7495d970311ee23c443e90912186129c97d80ed262650647024df3979637cc5ca4e37ae0e143a6f9cbcd1be638361d08b1e9be72ebc6f98bcd17722404705c903211d381e1d9939c9be72f3429f8bb898e72dfcb778c2482e30e6c0b8421180a6381a0b8cc7302e219cc1088053053e4f143cc8df320e6410c43983a107224b32439c87316cd37ce0b881a7033614e42a88e0a842305c433993c50f32084473b86730f3219641418e34842305c40d3819b0a72084424685512e3e37cc85a4e0b83d237ce0aa85011db136ce24685288f5f19243d74c738ce605c421f936693471c14281875e932b192489a89629327015409881dd21e1083e36486d10da61b042a2853882e305c40d3820e85f304c409a82f890e7118c5de4613883e316a182c41f2791083e0b881af041d0a1604b8c8a841f05c40cd8c73050a1cc4395820f060a07748cf430582e231cc0d6820f1346134402a82850e621cac28184430ce63ebc0739335011a092c30993b11e563a4a107cc73050a1cc4395830503ba264c18282850e621cac63981dd041d0c166398171035a015414287310e56140c22186731f5e039c99a808d0c2609b49d8899510e6382c18246f1879e107420243059ee21bc217cc2f9060931ce0b8819b18e535162af81f698e705c414287310e56110c339847518e615441cd853898e712b40d78e0d1bda06b463987051c4635146f9846308c226d47a881f7299e1fe415990289a8b31cc6f68e0d1b663fec2af81f70fee1fe43f08dc11c6e351474d4e3791b23afc9088dfc9c1b38bc7788f5f1c7e3c6a6d9ce931c0a3bf471c8ec692d30e54886428582e2069c142495391b221943f3428592a619cc142896890e7050c0a48e96850b19cc23a89531c8e133c83a84d102e206b428084ad035e383474f814300763adc6f682851b6621cc7e78fcb0abe01440fb94cf0fee17d4a684db3a0ee419c71b855f07ea07dc1e687f710be52d2439c25d0cee41749a887c1077e517481d81d325910a167068e9f02863adc6f688731b663f3c2af828490e741dc833855f10e536ce12e867720ba01446d94e4782e2066c723496988ea25a2723c953299605c472381af1d6d391e4b484ad25923bec71fc13d01e2048ca6e87e292a74f144a94e3991b2468443a4e2581e250a26f3c17d2285254e0b8876312a537860499316868f0b7c1a3400f8196003a645c0cf191528b6aa88a2c88db107c2364d6383964662637c14311592aa62a89176949b29345544a178296285a618c24d2639049609d8124948b096c7ba4a3782863a0a4b5c24d2a691ace2c486b28457184c115495180a629123b2c5531ac51d8632795ec8ebf10fc4a8470b81125aaa2e3c64b2db913361d99136898f031c618446d819611b2262c6df25b50dfe3f088d885f714fc37a926482e305c439787311c7219cc1458673087e4fcc0b8872f0ec1084626684d303cd05c60b881a32bea171c1cd86730aaa1e620b8c211033e0bec6ef817102de1d7c17d94cb1ed237b476482110e0a110c6f38e9d06fe388cb9981f70ff2370471a8f21282a21d21bfc705098a378463742fb8422067c108872b0ebe532ca3d8ded146e19cc31b87990e421404382855512d639fc18482fb1c4a3dec38584c9098e0dfc143c051050d0dfe74e837e8ebf1c143af82110eca391a3afc75f04221caca658705146e1d2471f47658d821d92723c7491ca531be3928c6e9bcf444c26486eb05f6378436b4c6fa7260bec8ef49ad8aaa455a108c9ad042205c40d981cb210926b610887619cee196471a42e58dd2184c39a4211935a08440e685c684eb04eca184211935a19cc6f386370e561c840b88e4700aa072409a84d3099204c487886d7277e1e6487f876118de140418282e5231e084413a4e479c8e19cc390817103de15548814e47935a073c2e3c5c70ce61c848814e23a4da52dc2744de7887e54724d6c1b302e306340b895f4932b4f9c1e086591c291df60e985e1932a5132107cf6f1f8105c63398171037e075c107828b81b25cd20b8c18d03261c14390819729961cac07385030a0239b431b81d318e6076c723867302e2131c936947b077219cc87f828b0bc2388a145c28b135a0dfe3be852482e30dfc0ed971f003a023436b81711bce0edc8814de79bce0ee487f4e6da996083e3958e6c82e301d40b88173003a00d436b8211041e09d28cfc9951e6544ce04b91c6a20749ec3cc50ff87321e62142c2850ffd42167fb8fd720f70eec8215075a0ea42147ec4e558182033472a48b3916616d282cd19f25fe5d4c612504fa25a44cc50a4ed985760ae40464e9d829204f476c433b82863a72115c22b0675411e19d822b051241ea7e4c43f1f9140a66e08f2e9fdf) (ReplayFast.packedGroup 6 0x59fc19350298dbe4da2813c6e516f9407e37f82cf11c1404e33582bd27493f960f5831503cd330e63c900683071b4436486d303061512422ccc306a221127f1c6390c7e1a6a7dcc6cd0e693e2663090809eeb1b0c3658734868f4d341a34e8f946e50dc7474f719f5602fc7264f6fa6763e443ea45238a4614ba7b5c25b04ba3f927b3c3d5265d3d8e34c93fe9e573d8c8368f2a9ec741b47b14f5f922e43a27aec4392b393d5e31c863f0d3d026e04d824300693d463838e829e8b10f499a4f3d8eda1e6279ac64925493cae7b5855b1ebd3c8e07694f92be506e679e81b91e693c2eb8c8fbc81f7579c07d86909dfb1a643cc4efba2664f3c97a4ef1863a412a770c4af084213ea76bc73b0e6e1ba49d843fb87fa0fec04594809d9310bc211905e9d8305040a68ec09d87052409e8ed69d7f41f477c84b520c93a36078948692232444746422f9b5a08ba74fc71f0e2a1b5a00fc01f2db53a764398bcc9d2f1b7c36e8a749c07091c1a14db39b66380a741c6eb275539fe8388f669cbf04fc7614e5395be1dd2538c6dd0db61b7c53840e78162039a44ecd87113937ce331847a913b46f444e4c2b9d8a3d5c25a8f6097b756949714b7d859657a255dc4632181269ebad89a6913b22743cc902a913b22748ae8aba844b08944a24abb9be62c6444e8177036e02c40da8df3203e3d147858e531dc22aec5be8bff16fe2f7425a901324b230ac8064b7da4c240aca3e80cf019a406434c8fb895772ff45be8bdb096a404c92c900d0b822aea729c029029e444c8cb939e98430da46104e2dac160c32707c6c30d961cca667ce0f199e15742af90689c1f3d847b2855b1eb9381e8cb87329be7195c44e874d203e3d142b0855d2032409c81586990d0a3ee41e083bf1fc6400c391871903b642dc2908e8b066e46542f793f09b7b09649514db38ac238b2667d06f0ac241e2639cf6920fa15748404bed84ba457a44ed5ad11392ca68ff91470ef129ee38391f6913b227480f8f450aba155c813489da03e3d140a58a7b17fa2d1c6078c2f0a860e848139003113a078c5b78e5e94f729ec5998b491676333c37b9265165129ee53d8f4520561e645f68bff1822121c5ee86dd0b8a2bdc9cf85eb0c1e31ca5f6c3a124c231845f64a7b94f62ccc5a48b4714a22cec66786f7090e426a53dcf45183e40ac3cc8a7b17fa303c61784870a865c1c9164a7b94f636cc5ff8a8b090e0b2c36f85c50eae2bdc47b95c1132230a26d9ca7b074249848018bed0a860ecc56d4beda006409c84f81e103c63b84af78e5e94f729ec5f68c711821333e4888b48991358c4b0c87f6935b1a144d64c338c7218fc3504a13999e3e2479c49d58a7e2752502c3b3068527562429400935b1a3432149a3884610a482448d7888610fc34f45fd8bfa3cc40648e028bfb03340638e0e88db10fca8a43f7822e10a420e8dbc85f31c4c9dd420f87360fdc17c81170b4a083c209c9d5140a0fb44c6422188a211b2107c2f908260fdc10785010a060884395872f0f1a35a41c885fc8c7b045c01f8011198e013461945fd8b4e17f45098e528bfb18ec31a8d4f0d3e0f04a4d8cfe84430be420985d50442132c4d64413841e0be431d86410da21b4c36786350d82140c3828501035a066c0d785391b66133c87a95150bfa1caca5286a087ef0be432083f7082517f6a8a8e070d3d104e17c85fd041e235c17c85a7095a104c26784cb13461cac39785391912015c5208d37198e36e46ed863d1ad13226a128011022e00fc00e8cc71b72376c6b48ce3083a097c619c13f17c303c491149a385f214e46ef422185f2045c36085030e0a1404256801d044208444d18c891b8a338ca118db888270be405685010e0a14e436885a70b52104c27481351bb214fc39e8b1724c22afa4d6c70505f21b44b8f81170d82140c2808539044208444d1895519123714a568c6484430be4107863b0c6a140c34e8731044236ea107c20f0bfa0be2107c2f9041e19041fbc5511b65083e28082f907ee16942d38171041e45ac9e2827d0b4a169c0568799178a334c37a866516962f84b668c32841f0be431d86d10e0a05c46f989ad0aaa1cbcb8f96ad041e4fd40d1819f1ac5083e00e820e9cdb45d4a804e5393aa0b0a509ca131ca60e845dd92bb11e242448a78bb69ca725941614a1394260b0a723c299042538e61de90429c0f0afc6fa42f987224f1417c82bd1c0d0b0e16182c50119381e1cd82f91c0e14042a8951f0a063b62703c1711be5235e3c688d685f34f1417c4abb87da308a51cc6f52d611aae3ac86ab0ead0be61c882f891db183c8f2484b8e861bd491f91668d0302e415642f98736212c17c88ed0d01255e589926115751a065cc8b93172e2c4c5c88637ae060e8429f908f2e0e240c28787a912ad0be642588ed109613ac17c8637175212145dd86dd257623dc43e84a307c617045ae83ed176918de27586370d021b7495d88f710fa2c5cb8184a307c617045ad83ed17551a065d886378a7e18dc48092811206423c1d08b048c6f12145908a3916c90be642584eb1c0e391c42585391c7217041f182f90d022eca17cc22b0a021704a648027231e140c046926d0e561c8438286371cfe1b5c82382f903b2416a340c45f179e2d9c34092ba9c8f2ef442586bf0e0a14e45d98bcf16ce38e437496c90c1e))) (q (ReplayFast.packedGroup 6 0x93468d40f99932359ca1a8cd4813f370c2ac85a70b5628340ab944119d615a407c809f032a37ac2c88599023a1cb41b093df1a764674a1f8d108ad30034506944119d615642d385ab036e32c4396856f1a620d849ef8569198a318a2b4c5690052264cb2e4c63a33a1b2436885a70b5200442718d1f18c6106462e4cb1801a33ac50694410ab2169c2d585971a620d849ef8d3b198a347c68680110d921b043998dc3022e00fc2d385a922be318c44784ad297a533c67e8cb1243e33e2698d113198a34fa65acd31290e34d2659ccb3049a32d269fc11707c633cc9fc8c590f7e3362675c00d141a370c2ac85a70b5606ac0c885910b321cb4675836102324f7c02d8dbf287e345469dc54d005134560088d11998a429a675d44102ae18d48898ceb24720a42675c63519d60ccc0f2829b052133ae66280111b7e43ea674cce9049a33aa686cd21049a34ea506c00d0ab22834009cdc3022e360c6bf8c5900263272506cd331b8615642d385ab141a332c62180111a1a24ac9ef8dbf1a3e06648534d0d9996310c506800d1b86066465e4d09a386329a65ec011022e0f8c6c78c9d1a2232f475382591465332e0068559129d324667e8c91286a334264bc63b0da21b4c2d385ab125609fc9ef82ab0552332c02d4a0d8e5a16640cc85590e5a045c5068dd4929f045c6c18c9d286a336245ac1171a1218f66a688b5192d0ab619982ac801b00340c9800d129e33dc68a81ad072a444c31e4cef99d6094467743459a7e0d1412a8d0c98c7370c08b803f18c5253e6cc800d233e370c2ac872d28820c040d691131ea645ac14d8299129d45ae6628011233a43ee68f90a6998b331487d50a7822e00fca678cfe9ea7510487b4d9983520032513d16b1b3233f2006d19f0f2e003467b93fd003a15645138c4f001a33dc6f88dc319c2467c3cb8d331ea63294628804f214e370c08b803f299d313e6e1811719fa33ec6278c909ea733dc9fe86d31ea64c4451f812f21e1320e028804b1905429e128824d1a193d4e67b90f71be30e54a0e4c63a20e318c67e4a27a33e1e5c0068cf727fa0a0c0d78591144e32946f84dc3822e10942138dc29be318ec64acf530551289e2d285ab0b52289c4b480af214e04bc01a4a278d921b4c903400d9a66045c1f1919f0f1e02b42ac85a70b560d3c396944f144e164429d8c95036633846f893df23420ac413e800d2dda0e8c8c451a18c7646d400e4df1862e24ac00680570039325651385910c76169c2d58283192a4f7cb3c82a8992b0a241418c9500ae32a48534c9585120a0c31d91b505520cd48534a27822e0f8c8cf872d289e34cc2ac803f033606bc513827d19c237b48ce8c51009e37c464a8cfd1aaa2e026f8cded022e0f8c396944f19c209f46998317001937b636486cf00ae0a6c6548f6c801b045c1f1944f233a00346284d33a8ca51d2670c117003637c467e8cfb189f004c626400d809e045c01f87b10f66370440c82351aca003468c9491189d289e0d7811707c6513c01f85a70b5637b451393df287631440278c9519fa32446aa91ae992b169c2d593df18a2013c08b803f2341314608b8c511a6a34cc0098c9498c7045c01f87b1220e37046e18ce11366318a513c1af06c60d8451351b3822e373c6e28ca7002631928d7c14717014686a3294cea33f16640d685990ab246660d7917f822e375421381171baa372c655801318d5367e36486cf062a0a7c7b64d55822e0f8c8e24cdb822e0f8c6ea937d1b963554655814701a23424a244c9f822e367c64f943519b545de3b185388c7b004408b85a70b52373c6718d1d1ad2331c2138257069603c43f3863d290e12b4a5e8db8a2d705340a58cee9a7f0d1469f50fb99fa05046584d1f809e013465a4a21a876097412a8a211256347a684c255049e3422834c07700e211fa7acc63b0c6a1a74b2486a09ea718ecb3c4cb9997233bc09f8cb0997304f40a48cb89e8f0e84b924f378fce25d2761d03b0ac240fa760c43327e1254e92089529b6f10742138db69cbf3b047618e5f1e6d3b1e0b8800a93871c1427086bd09c6016495789c292a73d4c7498e4d1d8e254c7ac4f4384a6374a79cc1e10bc13c0e12f8f029d23475c8f4433b9d22052419d4e919e7205147484e7d9e863d047a34a37946e39f2826c4e100b243ea35ec6bd0d86138a75ad0691d6a127c826515d822e329c67194351b9d456e96683a11d393a3e09a812b06d539f6a1b8e8f028239f2760c14b1d8144963899124a2af2a6c13d9077874241da8a1c9a92b3d391e13f8e46a26f09741b745038a06140404643ef8c060fba89ac3a30df246bc9de49a98c1626a2892c13525da449288cc56127a1440e0e484e4a1ff10ac27d4f418aba156c7a04a699fd629a2040c083010143d60a38e80a16f428493f4f47a03615847a34d23890e14f469148b38c8e22ca84fcbaf0a862e8a84dc27b17b1423e37d86ff15fd010e37f8042a10b14ec8bf50798cde54ca6f9c6f70a8637ca83bc3a3153141d62248b049097167c42550718742496a836d3fb1135419e8d291b2a0bf1bac82f460d85a60c42120c2410c1a567a82fcc210e6d416e0a9939092e30e8c54f46b9ae060e844b888ef22320de2340c66f0d010de635c8378a0971b3439b493b8dbe24ea0c3c18727b2456a824d0251dca12cc8175047859e) (q (ReplayFast.packedGroup 6 0x1cdc67b869505621b4c87e941d23a617ac006859b235216942d38a83150a29bc5438a890dc218c2004c01319ee1b0436487370c6a00246d48cbf08ba09b414940098d821b2400987370ec633dc00686d10da614e42858545035e37c418880090d2a023c3c0800f129e016c67d93e514d1016e00d8ca326b22822007c013022e146c64f83bd01f100260098a27022e15a41a28009129e016c67d8d55001d016e08b83e300b6328c504809d285a52143ed87c328b90026009851b0c7a15a46e1811707c6342c1e08c991ace50b424f8008811f1a543cc405b868a370c08b83e319462824004849f1b4e17ca009c01300b6064c3c28d8680b71e1449081b70f0a016c009944102ae0c04889811d011e03a424e8daf12561cb404f8cc50022373c68e8ddb198e36e418987e7290d24ae3c28dde92431e144ae80128f0b004c0d681ab2882368a02dc01300b6064c3c28d8680b7004c02d8785283e06dc1809113198a208608b8cff1b8a338cb0f8c648f0b016c0099441035a368a02dc05b0f0a33fa02dcdc3002651040068117007e169400d805b0e5a1e14a0f8dcf1a3a376c0a582590b62280ca6747858356004a04ecd1b0ac2346202dc0130356377a009c09d19fe1e1404e805b002634cc006892103760274699801300b61e1400d872d022e00fc1f186c90da21b3c2d285a70b561b04621808f093a36bc04f898904d63804495827f05ce4f7ca1d882093130034009805b013a1e1469989211886023c24e809f0e5a32f2490c72d032e254400d892092a3045c1f186c90da21b3c2d286c104d60bfc70049218e5a24844e989889243045c01f85a70b560b9c1b093df124246740478d1f093a027c410c7b10fae045c6e78ca7270e331a3c2cddf013b166c006801300b616ac2d48539114a431a02dc05b036a016c3c2809d19fd1e1614181b2813b016c6ef872d03660a2400d811707c616946e78ca719c6353c6ed8427093e03b4510974913ae5a4a02dc09d00b6004c023800d08e9016e006809d00261d8c29a87852a16016a3c2c00d013a169c2d280130d921b043b18733134e32fc8c98399035e14d431d86cf2a2a3d64410807101021e1419a8f6c90431b446728f590aae27cc040409d802600344c98539104232fc8fc809d1df9208636986c10da21b242a2863b0b4e16ac410892b12a1264e009800d132632fc8fc89d38d3211d24c9c00d035e1b2436886d30d8214e42a2863b0b4e16ac4c4836112a34f7c64a48a580ee01c423b405b8c76016a31ec63d022d146e6488116813b1e3423a405ba43631846f14013801a370c009941f00b646cc08b85a5082602740748d091b9d016e8ae801380b6003400994071a02146c8bb91a88027016c4528199002522960cd805b914a46a445294070e5a016c137827d035e37b48ce894f1326054c4a78d011a66169c2d4895109b210624a8cdc3022e00fc1f184451b5e3cec4a8499384fa1cb46f6919d1b8634cc08b803f0022347c4a8c7b11b82045ca2d80ab19bd253e5248c4c914b253c4a8872d00b6370c6998117007e09f40d78ce1189e37b4628919d114925468cc894e80b7016c0d88c97104114a63c082a880b7016c00694130c821b443b185390f32154c2944569803633ec0688cec80b7501c4a7940723310036369800d00b615a467b8da9010e09b44a895bd03260c324a8c56919ee00346d4826d197e016c31a895118860a4a4a8c56919ee00346d486c10d921cdc2c1826704961564008808f1a3e127404f89d28ad3016c2b48193288206446d1456980b618ec2b481d31952254415745698ad2003402d85791325274e69990a69327023c24e8c5d070e00724c4c63527de0a4a2b4c00d0d921b043998cbf0c6a26242b481bb1be20a4a4c4c00d0d921b0439991930b4a169c91d8473197e18d402d863b032e0a44a0e91b5184115a602d800d0b06066c6c94387822e16944c489d307da27a202dc00d070e016c00685690af2160c4c981b70602444c85a805b1ea6264e2b4800d0b06016c4aec1a91b0d15a6006805b02ae1b242d285a70d821ccc8c98273247611cc88d89390ad259ac2b681b7116b0c04ab745698d921b043998cbf288218d40d4829080b7003402d838799ee11046a48da9020f020c23c405b801a1b2431d85a50b4e1b0402d836906ce041c0d985830e66464c65f923b236a446a083c05b020e0e540da41078da606bc64b90e480b734cc08b800d0ab200fc36485a50c6a169c2d586c127de016c0d9856d0b061ccc8c98cbf04e648ec2398ce5127236bc0088c5d1fca014c8b293df116a441c6ea405b80b61e5c0068583036a0a0c36886d3070e041c65485690c760774154456980b61b443698797001a160c0da8387020e32a4141863b05550e1e00680df08f201dc05790e680b7003406f93ef0da2156436486d30d821ccc8c98cbf04e624e40838ce500b636bc04f83870ada079a1c3c1e51a2a22d41998ca4813f36dc08b400d801a1b04364809f0e6e1e5c67b93fd0039003636086c9013e1cdc3c78cf70f2e4ff400686d30c6a0e1c2b4895d052a351c878829f28a608cc8ab8cf48ad3332c00685591a62027c67b941d1996003436986c10d921cdc3cb929f144e370c2ac86350b4e16ac0d59113023a00440749403126e374421b8da5214e33a46598d7b03ee1fdc3f08cb5290e) (ReplayFast.packedGroup 6 0x6c006858100ae01dc364863b0da24db4a2c971e8037003402c80550012283c1c38c5d00ae18eca2c400d803a0274006808f0012006c2c2800d0c761b040c781a1034a358c024950b2d5a060c6308d8a8037006c00ec00d1b0d006e006800900361b4c0c781a1034a016c0048581001a18d4360872f0ece007204ec00d00121b4c0d081a500b743f4a3b401b801a361c00486c10036161c0c781a1034a01240c1859b0a71006e004800d0c6a1b043b3801b031e06840d2801d8092060c29c401b801215640d081a522fd0036006801300121b2431d86c10036007439a858d0346069c0c6819f0baa358c024878918c23762024c6c90d9e016a00ec00d0e5e01246ef401b801a004c0048443002307f49b6400d80121b24360800d00221ce48fc89510b1e068c23a869921ed0046004800d01c61b24360844127ee1cdc6a4858f08fd0036004819f001a004400481a7022e0f8c13e85a50346373c6ed8dc518ca329cba48451093e2da2008c009033e003436086c900221cdc00486950506166c367801b0f324efc00e805b839a07247b640118012067c006800902b60a0c138863b031a0e546cf8ded27c251ac157400d801a1b2436087390c6a25440088292803707f4004400d8012067c00d800d0da637c41884049834e002200dd41d21ee00460d18008801b370c00485a70b5608fc39681851b5e00341738301256e0bfc9ef8cda801b002431a93ef03460a4a004c00900b6006c359805b013a1b4c0068119061a09fc004801b0e56027c02b820f00b20fdc024805501f2014c1748011032a361a008c117007e004465c80ac8233003402d809d0012006c395809f2ade03e6520805700aa1b4c2d28a930622474c48c89311896363a04fc00d1b0e027c04e800d032a06ac07c8d47023243c2107c20f04be094c693420f9ad6094469c411980b6003404e829f023103e604f80092226016c00d81ab032a1acc02d809d2622203c68f930b0012006c395919d197200440068cf3022e00fc1f1944f015b1ed43e081171afe31644d98cd8813f002400d805b0d66027402d8a93001a474c369800900361cac08b83e30d9218d42d385ab289e027c0da81bb1886374468e833b1a6e00446f4409f813a016c549800d23a61b4c18880ad013e011c5348d7e813f02b429c805b00121b4c36086d10d9216ac2d490c70a8a503404f800d00361cac08b83e3289e027407c81e1023308cc67940f99526474c08b803f002232e4988880f233a457c6798c9d19b21f6c48a40ad8012016c28385051db10276004800d011f1cbc6c9405b8012006c006872f2805006e6c9800d8036169c2d4800900265b14047809f04fa00340d4805b0e5e1cac35983f70326045c67f8dc51ad23dec6328ce302921144263401b801a169c2d4800900265b14047809f04fa045c01f805b0e5e1cac04e859b19fe347419d8ddb003636f43398ec70f310276047805b00121acc395872f001a169c2d480132d8a027c13e8559022e00fc1f18cff1b8a0cec7bd943c811f0034004805b0e5e4fd202dcddf001b06b4006401389fe083a006c009001a15f410781af033610fc2be808f001f15f4236400d801a002436486410da21b0400787350afe1d8c0cd80ad001e002436486c1001a1cd42bf80130aa645da009c00d00261b24360800f0e6a00242bf87630ba5004e00486c90d82003400787350afe1d8c32086d10b4a066c009805b12d20274056c5310a71027631d852880b718d48c540138c6a18ec007869f00121b24360800d0c8a1cd2007c00d00121cac009819b001d004e31d85a50c6a169c549826d0d425cea007c00d00121cac00785a70b52004c10796c5013e016a047c6c90d9e142438481551ed9016e08b8d051b9634846558ce71ada095c85694848027003c004872b08861b2436085070ad608440d781171a0a372c6f18c8d18d610942289098801f0034004872b1b7500360cd8009001a15f421f820f1f590036004873112a21cbc2d385a9001a083cb628daf035e43dc6f6919d022e00fc6828dcb1956339c63581432239003600487310e5e18ec31a869b12a2045c1f186c90c821b442d285a70b5213fc2b587832d8a14c40568de3213e06bc6408ded05a2334c5df4009801a361c00781950011003e0098cf700b60034007941f197e500a007c013001a33dc36990fd283a00240cc8da2801b016c004801319ee00340cd800f283d016e004800d022e1694209801c801300340098cf70012003e2d385a5001d00260048d8700b60024a0f8013144e208202dc009283e06a48ae4009802633dc00685a50b4e0024007cd49134d00260078009002633dc36086c90e6e023c34a893727fa10dc04e805b129e045c6e180f919fa33ec6688cf90156024c1e787c12402213427694b481f351dc08c8d7321e1027e641829b1b4902760098009001e023c0d58cf70d821b2439b869527fa51dc08c90f1053602746b98cee813b004c67b86c10d921cdc0478937086e1a549fe8009001e06aca3b811921e20a6c6d28dc3144e045c04e8cfb189a032ca25409d802633dc36086c90e6e023c49b84370d2a4ff4004800f035651dc08c90f10536369408b8dc3144e00fc00d94ce811f003c009940280b706ac004400f835a00260098cf70d821b2439b8009001e11740d8400f8026500c36086c90026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d42f5860f0c2a185c303856d08e6446c3c2896f073a09041ca905f1842046ca7d42418dba12145268bc907ee427412086fd15c50fde1fb8b108f07180c07995af0f2e466c80985eb0c1e185430b86070ada11cc046896f0f06255a3c2d65d2cca113c01982488f0749dc5ac96ef173d180e2998bb30a6656bc07983290b361e5c301856d08e6466c303919712de1e0a3b3c6510c9a2dd2301c7972025166e1d08970841311cc238859a81e7478c07982090b1b14cc29b8bb0841314dc0798bcb2b5e03cc29985370b1a180c331849d04122d9424e8df3166e0e8469e87628daf088c186460381e657922c6c53701e62d9430184850a6e03ccad78bcf0cc646943258b210b1a241c4828903159221b4453887d228a1be4ad5902702c629ac1ca8185274e2f02301c53701e62e5a104cb6b139a2f4a079c0f3041214cc5d7420981e614cc301876704121a9c24ec54d11ce1b5438981350766597424e46a78cc61a9cb2b88f1212223e44538649162e0ecc36b83a1229e45bc5f846d78cc61bdc2a3420996822ddc5ec909b04122fdc2a686d70b2d082636e965711ee4adc1048a812c7a306a3b3c3810c0703cc29995af03d6198c353965711e242441f293d3157d0f96ac38a9e86532b3c9308b2683d719245a08b7717b22bbc84d86dd073e0b3c95a9657075220e446988f917ee18a4317886d2292117c229867907c60fb42f583e481e703cc0f58bcd16c62e5419495d12da10ca693b8ba283d703cc0f5832916ae49dc1d98b590a9a239c09a87132cba1b541a6824320990ca60f586630c920ca407989cd0c061b748a696d111f2058c45383b32b922c541d08a4722de2e823b0c143299d180e119853b0cc627341d9965d0c062e3a0f5c1eb16cd1b5e1d981350dad07ae19480f317321d9c1d996d102c657240f5914d11ee2e9cba18b230b2e4adc3ee8a6d21160b2c998460391ce04d438986d5093b1244121834c86530e04079c0f32b5e0ca424e8a30865356bc194836f92ae175c54c8aab0bae1b74b2b88f710fa23e4453886d124649dc24286630ab20e844a38abd148e1c1456285c706de2b0a2e3c6e90c06196cb26436f87da5bbc6da85f90b8e128c0a3836e8baf1b7450e4329ae8603ce07995af0652127656383eba4c22c7a194cb5317d22e2c58084850dba1944940839f059e1d5429d909d11f2165c37e886d08be30e4a8983e307da2d1461a40f38a6614dc60f849d0652255c36e965711e242440799587155503ce36e965711f2229c45e886d11e223dc93b86630c92156411996d10a76165c22f970d2a2659d433e83eb07da097461b87c110c617ec2eb80f28b8b2ab49308b06865314dc299849d0c92307c2ac8785090a1b741948b1115720e7c3ac85c5059e4ad441c909d11ee2dc494e88d30c521bcc8a48b8908be08fc33c968b0bd64922194c6dd090a192494096570a7623e42cb886d114e117ca8983e307da0ca457d8dad168a17acb448afe8653117cb2b88f910da544c1f188f70652293494e87608653117cb2b88f1218623e445386490dd61e241cf82cf2246427431486f306511e269428b4e8f0b19245978b6d15ae0e7c3ac82cf11f223c443688a7227e430c1bc81650f0a0e5453a8351098a23fc70994728f0b3d24812814b1c2651cca178eab0356387224ec175075a454c95686c50d9a1174399827327c202042f789392d1607a48a4853b093a2e649408b668ec329b43b0870317911e0e55f8b9b07522c5a1c6c38d1aa11d9e29d9280864f0d5412983268d4f1a9c36e8547164d0f966d68c168413540c9a48c170bd65bba079c66310fa46ac32884490dba12142cf86f52a0a2384b668099041203cc0b496a30fe20f9444684a309525a740a384fa8ec743548a389092db518c638284910c611d865658bc325b21ba49378bc88e9f04ec98b470b943e3842056c6e507460b2424280ad24551b5e27087dd03d91b4e1a4816126690026004905a85fb002417e46d180123d42367c0091d3d1b2600494048d8300244d646a180123a0a348c0090d2103ee00480fa8d3f0024765469b80124e42344c00928d91a0600493ac8c8b00249db46438012477a2f1c0090bc50cc600483308c830024ae5463d80121c2a31dc0090e9d18d600495648c6300246a542a380120a8a312c009271d0bd600482f4866f002419b430780120c1a311c00929b517ce00486888bab00249f545d380124afa2d5c009272916a6004939281fb002407e45a78012190a2d2c0090dad166e382905e8b1b2f2cac38ac88ad30f3c2024545909e11ba294c66b2cf5148e45794d4805b00b4019844b11e9146e93096e4898f198cb748962893b258c4789091119a5ae437c8aaf04662b62235cdc916291176362904a882710dc8c043f7969e5bbc597409b80a6026a1c3c523225d0d1636a8de686770aec34042f9814a3dc2174c0e51ec50b4609a82f8811f0224047405b827e016a120c6f7211d08fe33782408467435c46686a708921ac4950850e841f012c7ca41858dc21d820c1c46b1f3501e60a58078823318e4b7b41178076447207cc03d1b7902b63128622813f1b84934409d886e321a047c08b1ff1016e1288e4880931b848f8401d807a1e9200dc0e5087e4422008cff10aad00360498f228013002400e8d868013006c009800d00ee0044004401d8012) (ReplayFast.packedGroup 6 0x92c041808b010e4384139826b1eee3e4c103803d12e23ccc7088fc1131e395c0e88f05082a052c0a18fd11d3603dc4d387c1102a08d411b831702023cb24d3d45d1c21264e0d68fd6882b092c041808b010e4384139826b1eee3e4c103803d12e23ccc7e0898f1cae077c7ec80c71fb6019c20a87fb03ee15742af8fd12d223f3a20ac04f102a1ed49a88235046e10bc7e583170b9210547e8498f818e3e4c0278fdb012202d43e68815046a08dc18b83210b923cb476a84151fa226260a5966891cb1c1439b909511c925c67de81a71fad12f6264830680cf019c7eb428588824cd2033c06703fa3cca033c0671daa156414281d11e0a12f474d814312e206bca178e1092e3019c76a82850e17077478544bd80ce3b5414281dd096f06b478542859cae0a140d586591c210a1672b82851e0a03042ac8e9b028635da142c0671daa066c0e98f0a8157050c142406783fa3f5c0558fcf0afa3f442b68fd909663ccc09e8559096e3a6c07593a10fc21fdc0fb8067185912de0ca81ab0e163c12055c0ab1fae06ac70880ab03fa3ccc067813d1fae15640fb87f70ff21f846e084bd29223f14a5b8fcb12e23f6462284b692e33f5c0ca856b1e0a3a347e844bd9fae024c25bc1951e0902ae0fe8f33019e3f5c09e85591aae354c74d80eb096e38440fb94730fee1fe43e487e11b821f5ca14946f0b86120c18b86ff05921b94400887b2956395c02980ad09d602ac25144b79d3603ac0fe8f33019e3f5c2ac8d571aa626247e8856b1fb2263c48f93e30fee52cc622947d28e61f2425b84bd1f960b243728435100221ec2518ecd04960d4c7d8815f227225c24c7c98f1fad26260fe8f331fae15644c4898f83323c124c4c4eb1d3603ac06794b328e612b425a89512d5125c697a8e5692df52dc7e2495d83523c2a4abd4b71f95254692c8fca929f34943fb4947915e3dda49bc0cf01823f3c8c88e5692630a947c9492b8856107c212834b9fa23f2c7e284cb24b1044e075834b05d6044a491cfe125e9248613990b891eb3c7c78b85791e4123b6329860f0b821ba43cb91f711da53248f0802723e632b241dc4ff0e0a1e5c47a883b0d86263c39d81fd12421a8c238847321d21534407492189fe1e5c47a883b0dd61cec1378e8f0f2e23d441d86c309fe1c142a684e292330a6490248ff8ca229c43aa48f58a9a1e9430a86170c0e13fc3cb81ff0b2e25bc88d47a589fe15343d247ed939625244d789650fda2692475c0132d85239e64993df0e71237e03381f6915f437c10691152a65219607883210241083e01c820e909f235442e92ea90734074817855f1e912086728831f1c85203e05685928f4b01548fa4791889248623c4d4b70f0f388c28084e08d6f23dc43e88f910da22dc24286510dba0fb496a911f1b6a544c96884a304b210b435b47859e7a5a3a3c1d3450cba52ea38dd283258a4adc30a939a8daf1c1432046d3835a0c4234bc54d0c6214ec34b854d0aa22ea234bc3a12ca21ddc4819145172643545ae46318aaa15345de449d89fe07f424e461f891a465489d44c3874a0b3c2ce86e111c224148964399ab1a2c1426186970732011c5b144c396b218c458286970dee44b41cc93452c5614dc5ab8b5d1206451448388a70cc619cc17390c109860b94462861f274e4eca261c905110e150437b84c3090621f448187430b3a1b8446f82cf17b51a5e34b8a588d4f0e6c02346978c622d6492d8b568c630e84ac68b0487270e4c03d46038f1608022ebd72b1e99171637a96cc8b1b0b4c95b928323ba3fba253c2230c610fae8e6850e870314f424384c309da5694253432987422dda172cbaf08c62d6a104c2d70dad07ae09e80f88303031443240e781ce03cc2bf856b030214cc1c0850509fe13ac3c383b303d608245d98b990dba1214b2b88f710fa128c3838b672da20fb40b18bc3099a0d8c17242098cc61a9c1048b57139a2e3a104c6dd24ee121458a8b59138e0e840b18a47099a08fc5d041eb979a427c70690448303039c079856b03d616340c088ea83d7478c29980e701e6141c28284ff04120fac19481eb0b8a2cbc5ea96170dbe1b6c53a8be31db25a5a2e2c4ff065213acb468b23073e0b3c36e864912b62dc43ac909d11ee1bcc37e887d1812128c2e390ce8653198c2eb83290b8a27349308b2487d72b2c27f866307d61b74b2b88f121222af437b92770b3644b21f5caad159e2734566420989fe08241f58b5317d2256c60543eb87d608265808ad515c22adc57586dd13bd039e104850501ce141c16143f79c3a31bc75540e78f2e08242be850707ee1a8c30b91970e625b2438386570162039cb1f8293072a25a499c834903ba4c1a2c6c175075a07a21fbc2090a0e141416182090ad6141c27f857d0f2e1afc35187250e36465c34d95d50172389a104c797015a08242cb847308e243a439d91970f2e08242cb873b0d2e117423884730e0e48140d681290da5090633286f50ca249aa104c56d202502b607980ad0e021e42056c53704822f3c1208537172e090429b8ac90a6e14cc079824107ee56bc3cb86f9234a2c845b280ad14d61bac5148bc70cca48ac29d8d3d0412165a056c797090a1be437280ad16fa14ec69e882d0b2e4b1c8df8471023e08c474843f78b1a09063c18b990f06180c07995af0f2e1afc299919b2026)) (q (ReplayFast.packedGroup 6 0x130470880931e160e7c0d6831992360c643f844ef9fae13bc0d584ef1b8201fc72b818d12e23ccc25b8fcf0abe3f640f18fc103b2019c6ac8f2f077a1812277c7ef0fae37040598ed500fe395c0c689711e6612dc7e7855f1fb2076478280f109d63a6c99689150dca13047088093242226cc8a5816a898325c4799807f1cae063425b8fcf0abe3f640f18fd7035e3c2a25bc97100fe395c041919102b2057c7d885e11d3601fc72b806703ae078c7828fd913fa02cc76a89711e663f2c25d88d925be1f8c1758dc11f7a09d62778f76831b02cc76a807f1cae020c0c68fcf232205640af8e9b1f6209d449a946f1f820c7c498427592e23ccc3f087f71f7a09d4063870b1c2109d60598ed512e2247c799418d92e23ccc0598ed5027a033c13a8e9b031a02cc76a82751d3625c479980cf00fe395c26081d71f820ef47d8815f096e3f6409e806709763f2c0fb8435129d130625b8fd901663b5413a8e9b12e23ccc06780671e0a4f8ca3e8c4529663f2c25684351f5a0d447d844b781663b544b88f33019e04f4026807f1cae020c03381d903c624ac7828fc1123e0ef4a3e94b30ffa3ec418b8321095a1cc4866815f1f263f6c8c38313128d09d64b88f33019e02cc76a813d00fe395c0338d5904ea3f640ec81e31f820ef47d88a2503ee1fe46e0895d1e5d09d603f8e5712e23ccc13a8f0503ae130213ac15912e23ccc0598ed5027a019c13a8e11143e1efc256845115fa3f1213ac0b31daa01fc72b89711e66020c0699139230e10ec7e58fc5097652749b98e24816701fc72b897103ba02cc74d8fd7096e3cca059c07f1cae077c7ec89711e66019c08480b3019e031c7e78e1104ea1f1c7e896a90aba2e4a3e3c9711e66020c0aa8936816702cc03f8e5712e23ccc0a181df1fb2077404181f70bc215742af81531fa246447e740b392e23ccc0a1810900fe395c0ef8fd903a23c143fc87fb0fae223499680b31fa25aa42ae8ee112ad02ce03f8e5703a225c47998dc10106019c0aa91911f9e02cc009850908763cbc385c1af1fad02ce4b88f3300fe1c2c72b407f81663c1403f8fbc8983064c785432381d6554a18cc9711e663a6c0a180670fb21f9499695f31c4a1df427682e706a212b418b8fd11f62057c2f785088167058c4b88f330166355c6a988310f9a1f2c3ec87e50fde0c8c11887c71daa079409e8e250efa0e7437f83191d364cb4af9928922650c663f48fb112e23ccc41887cb1b823ef427794111eee1f1c76a87cd0fca1df418c8e250dfe058c05981e5073a079c29d80f1027a1fbc04b80c100962dbc899816906a2121c26044ef8512269a260c4ad1012019c01e88c70f6a0dd4277883d1fa2221c57e84c1083a3f123f4c9711e6620c43e687e50f8e3b543be83170fd11f1e4c9832312e23ccc41887cd0fb23a6c0a195f305ce1f1c2f0883f82a652c23e3c9711e6620c474d81430f9a1f64af982e70646020c19f83151f6252147bb910d107e437a191c9711e6620c43e587ef0f9a1f6404b80b301063e4c15383b90766264c74d814301da57cc5b7816b05ce3ef41918ed503c20c547ec8fb10a7a157429f83511fa2004c571432392e23ccc74d81430f9a1f64af987cb0fde03b499686e502d612143f28d571aa651bc19187c725191fa63f483011f7926b621080789327264c7de496f863e1df23f4c15701060daa3e3c7cb0fde1f343ec89711e66355c6a98e9b028603b499695f3290a05a40b584852d6a0e7c9ba477d827a4be2302ca251f6108d6259855b27a1020e0418234831b469c9d0408381063c140c68fbc846b020c7828235069e01fc90240838efa08d4041808b00ce25c47998149135a38443028fd90f8e27f47e7855f0f7e11444b747c79e66024c0338e5719161f1a302c7e90c0a3f5a3f4c9ad1c2225c4799877d0496019c4fe81df1f9e3b5449594e08c0b25c479989ad1c2208d40a4877d069e18143f48f391da9181602f9205035a3a6c12580830116019c23b8fcf022e10b47e28fdb1cce181488749ad846a25c479989d71fad1df64ef877d1e0a3f2c11a834f0496020c04581f113d238444f98e5714063f3c20f94e1135a3b52501c08b0106092c11a8fcb13d238444f98e5700ce54524f9c14900ce1f1c20f820e93af07c44eb49e99fae07c411a89d7869e06bc902477d9fae1df47e5819913ae277e4b88f3293af38444ef8fd903b6275a4efced50976275c0eb8e5729561f343f293a1032a3a6a4ebc1f1046a0d3c2f0477d846a0d3c4b8877c93a7014401f841d299d26b60ee85e0846b08d44c7cfd7035e3ef21a5c1911e0909d603393c2846b3ec44b88f3304e63f6c708823504ea3f640f081db1daa3c143f4842f0852108c1a547e98496020c045806729c21f1e23b8fce84eb3ec41398fdb04ea10a42118fc51f960f5404583f484eb092c7d882731fb6020c045808721c23e4c027826b1eee00f44b88f331c22031c20a8fd1046a1f1c03387b11b823f5c4d38f0503a6065476a82751d351f1e799806b027a052c0a18ed51fa23a6c0e9833501ee3c140148101095a3f2c79689a70f8e101a20ac14b085e1574a6742359f8225c47998e11018e09ac7bb803d0106022c04390e11f26081c02782731fb6092c0338d59082a3b5409e8321046a204440c87a70fd210bc214946f1fa23f145128e9a882b) (q (ReplayFast.packedGroup 6 0x35bc4d5451180b2011429d851113a21bd4332854722fa25b493289668a2328ac4f88a070c6e45f458e401180b21d443cc80450a76593c0b1817702ea0044515962f163900460b1853b00b21194500897f21b2574c4af8707269a245c397801088cb58bc8b3889712d9009601b85530f1a00dc3c080230ea20ec403980750aaa0094288831708ca0daa288c0370762008c3c0878d0aaa0094391877b0cda01c402a8077138a25244d789c1135619249ce8f5f0ba6167c37d8487123a40a44b24025a69a25249a687510cda27144d789b7138226ac37e8025123a1196a9187ec804b4d3c36f82c91a45008e23289cb0a22008601380250042008cb8e4511876226dc3c5907f0dce00dc29d89d1130a198c44c89a5135e258486a844920da26ea232c79313950ec601b82fb075614ec3ca8797076228bc232854913e911968b38903120227621d8c3b10a7615244fd86650dea265c23d89da876314ec8b389030f524d3c1d8891d004e56da1d8c5c900ea01dc30c91d9269e247449789ba87571e3c36942fb8bd2270201bc0370f1e014c4db8709139600dc039805500ee4f144d5870b0756259417d89af02ee2694284898509da41ac7388f1d1de6119477d42fb80b2015417d81630a22227c8a3913f22ea23ec45483b1092e07c40c790610ac90ec61ce88ee8757008c02983b102ea0eac918470b939614f44d781770eca26949ec8965076e256c4a442fb87724f6201bc709006d0106029805503fa5a1201bc0230042009401389d1139600dc4db8041135e0bec3cb971c85f72694b2f89ab0dee1b7433186492de256c44b2404180b2274402a80412a5e26aa020d277134900de4e589d1006e26940298055008226ac93b8d6f135e07c4b42404180b20114a8f89c105f626ba01bc9cb13a227144d286dd008200dc29f89ab2a3e26ba020c6630dba5b4c01b88f1008226ac84886f30df21ddcb8f8949073a245a384c7090f1627422f4c7030bd11c263ca805900aa26944db8793138a198c38484e10e1613b44d54709936e269402c80570e561c24a9c951f138226bc51c89848e17016402a84e11356150483f906a8da709ec4f1466780b2015c33395428d1f1a3c2d346058dd644442d2430d8da60c322f0c6e52c21062e7a5818b1c3d17662dd85a489df12142249254898314fc44d89071336143a25ec0f30b2112de12d825f0cf50fe6942892f087a1cac9dc43d9834a3a2a1a5c4350ad64d021a1c5bd07b20bf2092c0f7026e550425e405b9cc2016c0d38e7680b7398402d8e591c9a0d0c09288b51c750d0e7d580cd0506019a092c0551c8603ac01d813d06860c5c99495a502420b9c09287e6868700ec02d8e5900b239ac02b8e5100aa390c039807506d60b9c2e192df0fb612d47a18e730e6239ea17ccaf90221049602a8e430276016c72c80591cd6015c72880251e8639ec0928731049a39cc727849f0bb1049602b8e5100b239ac02a8e4302763d0c73d805b1cb2017c8af84210695016e02b80551c86208402d812505f2130471d42f9868637bc01c805b00b239ac01384ef05f212dc211841d1cf639a499794bf1c9e16b41fc44b780b6015c02a8e511c8604fc25b80f11c8a064c73044ef834239da1a1c1a91cc104961a18e4f024a0a24730412585ce00941a18e4f00b6015c02a88211ca20944721813f00b239ac02f8def007213bc71d81250fce398413e8067019248946e9841d1cf61766a958e6889df0b9cab7434385d638ec73081ad1ced016e02d82e700aa390c02c8e6b097639e425a8e73095a0d3c03980770a1255bc2bb8e3b1c9a0bac9f38e4f04fa398202dc4ef0686015472180571ca213bc2ec883500b5176602c8e6b1cde107c02b80551042243c72184bb1cf212d47398e5104a204fc02f8c7f22be39342bb894d08ca250a1a1ce6f00b239ac02a8057069e0d0c72184bb1cf23944128813f0e0e016c1a4883505a6243463f81cf1c9913be02c8e6b00aa390c25a8e7300ee01cc25684bb1aba39e21fcc0571ca2081c02a8e43104213bc71d956f05ce51e4402881107f113be17584c1a5c2049225bc251063e27221a5c7311ce50c6600990cc84eb0f3c01f805104b201bc421969508c603e20c6c04f246502ce9c592f4810717649af407f8fd61f8444987f711be13ea033c06700fe395c18c8fcf13fa06347e880b31daa01fc72b80831e0a07647ec84b312e23ccc2ae898f1c22031c4d68fca810701fc72b83191f9e03644b88f33131e384406380831b8206347e880b31daa04f4026806701e227f47e58421096a521c50f87e70aba3f640f18f0b2c923f6c18982748633263c0418dc1031a3f440598ed512e23ccc18c8f051e5e446425684b512a10c660c68fd1085625c47998561131e384406380b31daa01fc72b81d91fb212cc03c408381663b544b88f330fc6020c18c88d91c4a0d2c74d431981663b543fc818d1fa225c4799813d00fe395c03384b51f9627f47e780cf29c5020e3fc89711e6638440638083031a3f444b88f3301663b5409e807f1cae07dc2f0855d03c63f62041c9711e66384406387e30ff206347e880b31daa04f403f8e57010607dc2ae8fd903b2078c7828fc11e161df40498317073e4e5c18c418d92e23ccc0598ed5027a01fc72b818d096e3f3c2af8fd71fb207640f18f051f8203c427787e30242) (ReplayFast.packedGroup 6 0x438c3bc432985ca0e6c776879500f61dbc3398475065231842b3c55720350ca61d0807b095a0ca45ab8b930892192c6eb853f0ef2007c2b1856703eb451c437814b085e13e40fa85131f7e1d96187888a865301ec1d0839b0eca42941948a588ecb19cc23a876507662b023b2c3a11ffd175e37386a705ca0e6c32e876d1dda1e5403d876f08be175c2318b9307421d8c29d878518c22b04382813507661e247fe81a50ec91e161d08463172612143c245d787363bb43ca807b0bae2d5a3c2d5870df2240c8138fea8baf3fac194c3a1090a0ca4b6d8e37120618bc85b43298a7e2d72172c39b1dda1e5403d86730f0a2dcc172839b0f0a296c5c886e50ede0ca477687950cba1db403d86630f26241c4828903114e209c850927f0c4219f415882950522069410a8ccd26120f0455883b30bad1e165c8839b0cba3bb43ca807b0cc61e142318793120e21b44538751275259dc2f582b1052a029422a83e31b5a2eaa3c9c67327a60e8423a8abf07663ffa3c2c39b1dda1e545d446a78dce2c5c1cd865d1dda1e5403d86630d4e2d5c5c984490c96118c3bdc4c110da229c22c870ba5ba59da353c6a707363bb43ca807b095641d43318b05163213044b093fb16351a9e1cd8eed0f2a14fc58c407b873601ec38586a717711dde0d5954c8e171a9c38547658332571a3afc7130d411c2e1cd86cf172a1c2c3af876521aa2d8a3b2c7650e160e6c8a3877717161dec3bc4777913619743c84765979a1c2c3b2875f0eee2d8a3bdc39d074245f45874777a1aa42948a3839d07460e84484917d22ce2a94a818bc48ecb30d45c190a5073a0e848be8b4a8e1715643858bae8ebf15643858bcd0a7e2eba3a8c3ed116e21b496a90b108a91c2e29a8709873619743c246e78dce2262369c1770c3d171e38185c68d9f1e2c77646c785960e84b898ccc8cdb1b3c21b871f0bba135c907458382aa125a2bfc56f0b06161c2bf84bc8c0b03f45a840118022181225ec0110979199e008880e893b004424e461f8022187a079c01101e502b600880ac894f004425340e78022039a016c0110059006e008801a8c33004482f45e980224fda2e9c011228515e600889a88a07004428145658022594a2a3c0111c0d14460088c2089e3004444e42c380220b0a277c0111db10d160088344899b00444aa41ff802207fa263c0111b55125e008908c89230044657447f80221d7a23cc011188d11960088d2e87eb00448cb43b1802246521d6c011231d089e00882268757004455443738022450216fc01105bd0bee0088d068483004489e41e580220dca0cdc0110999062e008913082eb004489041058022446a05fc01122210236008910880ef0044863407580224342039c011220101c6008916280b7004424840598022041202bc01121d101560088bde80a700444674035802200d2020c011011900868ff84631129006627881f30ac9004600889ab0f4a0062008c019002201040fe966c80230064008856d0af2014c01089a5135e49dc0f24053875a0062020c0110082014c2b6857903b605d44b280210742410a029c17502ee010429d81630042014c02a896d2c5e27ea02ac53b05f625dc3d7889708ca25ccb768b1d0cce2502029c01120d224b40cd8046808301040f88189031e015c0e0805900a601540c58ead20823b9c81a8e65012202fc075813b09764c0405a4057804205d41d08964808305d44b2849702ee058c00880570336010429b804720d101061ce80210022016402a805b075615f427080750081016e4fd92610766252a02bc05700b645d447e802105f627ec965898a80b701cc0084057892e0e74010801100e2015c029805500ee090402d83ab251e5a3c1d88fa31dea39d47b2813d18a63f4c34c847e8763008429f89b687570e7435c8a0b22aa276a120c02100ae48bc4949345072a27ec92b92611f3227bc01191ac80b71564120805300aa016c7b48ef9018204f464442fb8d72272a120c0210022016402a858909c201d4020922f268a249203ac6f71191010635c89ea804300841d5801880430064b418020806f3e7418f8fe6804300649068011003200dc2b9856d0a9a00844f64037947a00dc4f1801900a6015402081e71402058cb68899e80e701c403b892d08f100de0fe8018804f193c2774025852206bca2f402180b2015475f4019914a004601389d1048200440128021130a192c331807300e2016402b807500ee26dc2318fa120ba0bec158867d11a24244ac389490032422c01b42fb8cc6015c02990eb054e27041ce914f0ba24e62120c02713a2004401280270042090417d81fd2b5e16544b2853b0742131a1d6c54900810bee4e882fb0cc614cc37a8547075a56bc4b643ad875a08cc9328986875b14ec4b281fd075a125a120c1e50a6e272a0f2d68f1395009e012801123c6009c4e2921d0aaa07942aa800b00b201540e78ee9206e1b1c81f41e5801626dc120805300aa0ee40f242419e565cc4039805900a6015403a8077033206540ed8f3b1d86254a013c39d0e96237495486710b4d00960089012804751e498f8d6480230ec40118751004a1e640138010806f459c4e04027873a0164022802700ee0fd42e089d113824b944dd4011806e0ec4011802500221d443cc81f100b2011429d85110aa227444d286dd0ba6281c120898c8ba7)))) (q (q (ReplayFast.packedGroup 6 0x118c49940a380f601f432e86ef2c56180c1cd86730a6e4b1400a830b042a08b487e82c7003e0064325838d0952118c2728b9117aa14f423a8566803314dc5ab8b7107f62ae44cc899d170e2ddcb4684ed0dfe167432386e10e8a14f41c7958b10020fa444288ab1162432c00c856325d617b42fc8182803f180c00f8b6700fa007c5ab839b002a43f4163830b045a01ec32e86ef0a6e4b14b15866316be167437080a315662dcc37c961d2779028e03e801f16ae58ac1cd92c5002a43f4185822d16be0b1c55586e10e861be44ea8b5a803f01f41cd8015061608b41c6807b0cba1bbc29b92c52c56028c0fa8bb502f62e445688b2b08920e9400f417b80fa58ac32e86ef0a6e0e6c9628015071a0c2c11680a303ea2ed40bd8aa323762b9a0bdc07b00fa58ac32e86ef0a6e0e6c3398015071a43f4185822d0146198c0fa8bb508c60ae437c96b1167a4f4c48388a72cee05ec23a90f883eb01ec051807d07360054185822d042a0e3432e86ef0a6e4b14b1581f517260cac96a88b121224f4c56041f58cc6192c23181f5172211243bd41f588c6198c96a83ed1172217443788d50e161152051c603173201ec32e839b00fa58ac37785370c060ae49628015071a43f41858215045a028c5d984630c960b1c10a8673013e2bec5a7839f02f607d40b181b104fe11d47fa41f5889256ac44d889f22ea0df431482e482f71b5436683ad0a02582c21b91031ea9028e1638b931692304457b81f5184a1d1c24287911b42058c2ce86e10092200c05281b109d61bf41d6960b0c1630a200ac39b00f601f432e83970dde14dc30192c52c561d241a78015042a08b4111949705b205ec051822b0d22016c05783e50562129c5c98b4918222bdc0fa8c25073e1e440b18849036207c41e444a79732118c05784a715de2d0460b8751073e21241e481f1246d129e32586a687cb02bc14a422b80f6198c32e807d0dde14dc1cb962b07361d24348848100b602bc14a82b1045659dc46a88d311a221748a290912cc22e441f292d527a62b9a115cb93065608ac37c8ac08657198c5a18b3b15421e4448393bc84570e848968907116e4b545da40a380f601f432e83970dde14dc00a82d902f608b4a4b822307364b14b15874916ae0cac3a186910902016c057829501462acc5858b790df2130a051c0a30df22aaa051c74316ae028c5588b0909862dd2051c0af0a7e233448191450456143c0b184470546028a0bdd2ad02f6129a272d68d013e01242768bf6895316745c98b4915ee2ffcb2592d50dc21d1c37f82cf2b510e3e37091eb09450ca65c983fb071e192c25484492d8e0ca2254cc11181a2b9437085b722d25bb21c7cb9307f60fb41c78c0c87f70e645bf438f87da1124194cc252d7e2fe216cc65d00fa1bbc29b8015045a0854301962b00f619cc1cd847518c2155c80d80bf98c219cc74e93b30732118c5c996c7175100561a786030cba01f43778537072e58ac173807b0736439416c838f05a61cbc396836905220a5c27780af034a066405f801509560ca43398e9d0cc61b5436682c708123d54272811f0d2e44d4a464015802a0ca609b8557216900563668673095a102492e949f08ea3a8c7cb8f8125d2201440587db002a57cc48a81471eb5005678c80151e290ae603e839b04520ae41b3830a857301f432e86ef04520e6c0d5829684574ac4289844916ad01f6ad7807c83eb2e4c6128d9b16fd01f61cd86cf00fa07d41cd822b0a6e5a3cb8a96d5213508ae03e81f500f619cc3848535176501f60fa839b0d9e2e641cd86cf03ea29b41cd86cf045607d4547865d00f60ae41948b11169e192c2318751013e175c424887f056201f215cc22b073619743b686cf1dda1e540fa807b0ce60ae414a8291034a06ac1fd8e9d08ea3ed480490f91d46127c30842b98cba0e6c0fa8eed0f2a1db4367822b05722d9c158848500f60e6c32e864b0952029414b82150d4f027c5e144a988c6192c22490a908b221ac43790c311b659dc31486612246268456542b985962a3c2428745184a2dfc2ce879107da1124414887f1136200c25184a90a2a435437984b102c614ec5ff89e50bae0ae435382971efe069417590b51d1e3f7a353cc2507da2a3c10a93391b4233349848659069e2bdc51f8e5a8baf0a5414880a5042a3682115c39b0d9e3bb43ca81f5177a07d4115832b87361b3c5b3422b8bae12141cd865d0eda1b3c77687950a1607d403d86730c96118c23a8a6d04560cac05281a504fe42a47a08ff50c231cbc80b422b87363bb43ca807b0ce611d4115865d0e920a5470c86591cba02ec14f8611054656cc91046118c221cb41d694a08baf07d41cd86cf17310cae1cd865d0eda3bb489482970e5a06ac7d4407d88c625840138db50aba01f2194c39b0cba1b3c5978b4904f61daa00fc64b0cc6492c29f8463214a007a193d3490e5a380a172c8a710da192c22c92dd0cf907d62eb86e70d4e0b941cd8eed0f2a01ec1d081f52b0e240c85083270c5e112493f8a58864f01ecac38903228a241c16786f90742198c1cd865d064e121428790270a7e29749fd879115050c9e331924b0df2561c482882f0656241c453886d16ae2e4c32595fd08a6116429f931b21564ea4b3b84290192052c19392ce83eb1a9c2eb86e70651007e3bc931b215607d400f476f8a7e) (q (ReplayFast.packedGroup 6 0x1ec46e0945b014e0254aa2409f802a28ea013c10b009216c453682170b5e00f42d6913f16ce112401389e1013e08ac47f893b22f223e40b28167091205f204fc02713c229b4085804916ce430c2d882170b5e00f416586e30b5a16743a2809f021a2004244848b0a1a08ac22482cb11fe0dec47c827902fb21b43d0845308b61f0406580a6821b2784224913f0d6208ac47f851511f205940b3886d08a6116c21680cb021a516a04fc02713c229b4085804916ce112489f85b1042e16bc01e82cb0dc616b42ce8745090e08ac40088ff0972145447c87bb02ca059c43687a108a6116c3e080cb28b5009e536810b00922d9c224913f0b62085c2d7803d05961b8c2d6859d0e8a121486a95ab100205940b38015013e12e425887bb004e128c43f887d10da23dc96888ff0196516c51d87bc813f0054536810b00922d9c89f95ab02ce059416586e30b3a1d142428801089216c410b85af007a16b404f8027094610b443f887d10da23dc96888ff0196516c51d810d8f8221343d087bb0b9e101a04fc10b009216bc2d88b67227e435400a84490b5a027c229886d11f223fc5e7409f821610bc53682cb0dc6027c08680bf029a220c41582ee813f156c0c1404994da0b2c08585eb0dc616b42ce874500921884317817d227e027c5b68485100200545c690970eaa14ec47b882705da0d3c9848ab926920ecc5c485ed0df62e2c5b895670026449204fc17d227e012413b82790c5e188453682cb0dc616b404f89e113ba08ac47f88f911ee22dc41385b705e20bb41f38145041603be07780ed0a29082e3d19460813f16743a2848507da027c6cd92d51b425b1c400838f117212c4437888108a602fc065876521fd01262d68049090a2d5c11688f1041508b6024848516ae193c22489dd13c2122c2448a6d0596042c371859d0e8a430c465822b2e1e1d541bd88f702ce209c6e382f104be051408887d510221e6c3dc85cd063608ea024ca6d05961b8c2ce874502fa0124400417d8b5a22c4478817d25aa082e47f822a82fb1d6c0be404996ce1bcc085859d0e8a112432788cb0b96082c11583ed013e4b546d096c7009222e421784b110de114c06586750a8908ae00a8bea8417193c3a2859d0892232c32f8a6d227e0b2c08585eb0dc616b447f85151bca23e447b816502ce22dc41392d50b6e0bc417689e117ce0f9c0a281110bca1f54118820b0f35080618787b0830b193c3aa96d111f223dc0b1886d10fa06120fac3ed0c9e112437187552da223e447b88b710da21f496a845b2a2602fc10c8093085a032c8e0417b802a1d545c6410b96ce05ec53686e30b3a1d142248b99090a48541f68db118be447c1ab89b9116222e4231913f110256ac6da809302165bbc0fa84af09620f4c40082cb059a5a8c5088a3b072625f20facb9914da05ec2428c5f13721b8c224835708c610ac88f88b9110202fc0c1c4fb2b9e22220bdca6d0dc605ec5ab864f002a2fac3aa88f9116e55fc2d98215042e08641f38b570eaa23c4861913f11ee209c47c886d17d2195c4ee89e1057a060c597866b2c8a0a4405281a3035e5c3422f9527202607d41ce872d142507d6165927f06f209e40b287a30f3e1f6c40f81f51e62034415b41f5aaa62a741774183872255b20bdc17b16cd05f600a8b8c82f7121453686e30b3a1d142248db118be447c4dc8357116222e4215855b227e2204ad58db5017e024c085817b111e1fcc27d84b1191e05a20bdc0cb0f86029a05fc48507da36d40a384a2803308043c580191641028e29d93be80fb12340be8010803319c41dc92792d5a14ec00c8b16803f15c400f407b8c3202242a3401f8ad602b200cd28116250056301801516ce006403e801515e60e6200ac01900f619cc32e807d0dde14dc301839b017e028c00a81a102121d2423a83610306007c0bd8c2483072f740bdc4630766528205fc22d2565028e03d86630c9619741cd807d0dde005429b962b01462e445c9844908c61304453867d05621e0a051c01900fa1d243688481014601ec331864b0cba0e6c3778015035614dcb15829527660ac433e88d3228a2ed4b308baa8147006403e801502120e6c3a4801f87da1b8495986d1042a1204ae140198cba0e6c03e86ef002a06ac0ca92ad0342046c30185372c561bac03d8295052e0ac415d84ef042a08b4181801f0c96028c05f866302f64b5400c885d247905ee0bd8b92817f04243398e9d17321d4443f8db51765028e1cd807d0cba1bbc301801503560a5c1168bc300fa1974377801503560e6c14b822d00f614dc9d986eb2c56180c08d81a1032a4ab414a82bb09de0854181801f0c960ac43a48663014619f438288d311a20bf48a2909109024ef4578966115cd007e5af8b57056219cc23a86470dc20064a5082a10532174c1ff867d116623442f6909117122c749e98ab48033191c3398e9d017e140438287390bd6213c50a40158c06197403e86ef0a6e58ac03d839b258a00541c6830b042a08b400f80190732028c0c193e90651060e325846302f6430496a809f11622b64598909127a505ee23186631722112417284c081470e6433190590652028c5c889cd17a1028e231866321822fbcb598adc8033007c1cd807d002a43f4163830b045a085403d865d0dde14dc30192c52c5600640518c1717c63094602905923fe) (ReplayFast.packedGroup 6 0x1a046ba820d053a1b0c1a0833d00d21cdc3368d790bc60aec02c84ad19ae4ebc14d8d7d284631f215dc5e305f60f7a034c15500d20c3c69483391ab6097c12d8d8d1a82110c15d9334861f01a41288253059b356c141c7311b1901a60348c9b0076055418b805d0b46167c1418d29009e08e440887f7059a33c409a830f18fa03043d3841b0a12156402e9630861f04d41668cf1062e168c2cf82831a5208e440887f71026013c0348c9b0076055402e85a103a2335c076879f0126315c06981dd03be35c46c480631afa10fc28480570b1231e2185c43f266d0bc6a8a8c7c859b0c5c2d1859f050634a411c8813009e01a464d803b0b4206f466b80ed059a1e7a141c339067e356c6b8828319e206f466b81550b42167c1dd8d4101c2098c8c38497038a35e46be830518f90b961dd8d4085b7098c02a42d989a235e4028805d028a108ca694283867e35c419c8221877a356a10cc0cf019a35f46a08263092d053661f825104be095c6948d8d1a1e0cf41a085d8828b16842cf84ad09a235e42118404813b54ac019932e80d30274034821719e102760308d5b02aa30fc125825b04a2097c12b8d411a5236346878497067a0d04889834308860bf46be8d75008237d426480dd219a31f404e8c570ab208846bc4069a22601846ad83170b46167c0348811047234a419f806b877a35c2034c0611c56356c0aa805d0fee0f041de8d411ae209a424b81e11afa3624031c0cf1a89018619a83392696444a02ec5a30b3e01a402e8cf10286052409e8c9b1ab632ec03083170672444c69493210459018602e8cf1027a32ec0a18c9b0292356c0a58d81027230fc092405d80ba06f465d813b0312326a02ec21900c601ac2d08cd700ba356c0a68145027e360464d8cbb0052071425684d118fa02cc6bc405d99ae085c64d813b1976051c6c080ed00c201742d185a1050622fc3cd82cd812e0ae60e28c7c85071cc46c6806b00d208ee2cf859d0bf508b62d1859d047508661168d81028e086211dc2e706060a0a116c22d197604fc6ad813b19360c5c030805d0b46168411d8d2904ca0eb40c4819d087610fc66b8c571aea35f407880930f7a524211dc13b1936018402e80690b4616842cf8239102620543e6823b18fa06fc66b80f10f3e0abe04982a1833a315a11dc13b193608ec04b82978312335a141c21f1a1d08ee03180b4845b0c5c03180690b46167c0de81c519ae31f404b822d1a5208e466480b4845b0ce46ad81450433326c10bc1a11b0907d62d1859f046d060e15e8475002a56bc0fa82190f32060c5b18b1f002a0af45e582bd05624b2c47888fd21861eb48488bcd24c20e8456396eb07860f1c1d9834f0abe3fca0c1d5af002a0ac40c1821711f223c447e88a72122430c3d68b0516ca19245b3866307425bac9e3867c842f060c00a821716c9060ead78015045a234c3d48183164245345894183802a08b446987a908c6060c81d864b07421d645e7422d88c656bc158967724e2198c1ff85eb16464d240c18acb073e40ea0c1c463053e060c141901c8457198c5e7421983ea56bc00a82bd08ea0ac49e283b924f208645b28671056200645d28bcb17625bf4325846323fe121c854889b0cb2229cb3b92710cc217ac5e393492b3e2b2414d839f1cc5086693c93c52b5e0864115801908c608b491a8963132a23e447886290cc2229c8619123175a49c4b038abe845b118c4b1899511f223c43148661114e430c8918ba124e2581c55e422b8c924f14338874b2b5e2d645ad8b05090e14f44b188f911e2229c89f90c30a1e18bc223862722464c6433e867b15564ecc2f682d516c108665b18baf246a2e8a0fac2bd177207d45ae4217ada62d5a0fac2b1057a56bc0c28f3513622c644da81f511f223c447e88a7227e430c3d682171bfe118410c822b22b60e7c33893c524f22b045ce8ba9210a0ed2115c3c3078e052425b94ce8433198c3308e9d176e4f141dc927926de2e748428ba8842f19fc33e85eb0c5219848918bb726922b020fad14d1725061600a8bba83073e0c717417d86b607cc1e2417b8cde091c84590ed055e103c05d82de82cf1c14b50416589fe12f2086c7112692422c87683dd2ac1042e979821e8007033c00140ef81e24b4a05fc4950069029ea599134813f0af4b224049857a0eccb22910d2cc9009e0138049165e56240248b57004e2cbc0858a6d15ae0b24ac68beb0c9e11244f086e306a2131493a88f911ee23c447e886d104e44fc3d682ed27da03bc10a821908b6114c21680cb013e2fa433b96930795027e05286570e7d02560fe86668093025400a8b67013e0b6c8a981632b5601245e7409f802a2f3c04a8b6714da121402495ab02c6454c36682c70d8a435437183ed0216027c25184eb236e0e442f585ad2c161ccc7bc91d91a5617bc25883fd030a1adc80685871421027e1c8801507da193c22484850bd61b8c2ce874510fe21ec43e88b710da486489f88f725aa4b4431986572b5608540528163051e454c8bd82c70d9a0b6c40082990bca027c2f686fd1601027e8a68c3a812b2d9c5368015004e2d54085897912fa07d2024c5ad228e23ec47f4027821629b437180490b5e009c478817b004e23c443d886b021601242d88a6d043216bc01e82cb0dc616b422488ff0456121496880bf0946114c065842f013e))) (q (ReplayFast.packedGroup 6 0x93c00042bb80d235040358cf1019a017461f806d084235e41ea932b2a3616e46c4855d057234a40fa88112bf10ae62ee91fb0b4d0a760348d4100d633c414e8d8d04e608e214ec24b085e0004694826504730f046ad4001819a0174000823798fa07740e3c3bf1ae1000602785a30b3e08dc40888150f4e1f3400080b48207025c3cd406b8872445c07181bd19ae092c0a880691a82168c2cf81c518fa030c97a87cd102a218c11b8d2904ca3d146ad81031b1901a62d1859f00d210e407280711ab601ac6788151222e01d4a33824b1b1a34a414e8d81020622fc40882390636071c6b8429d82a2016461f820f043f04dc3128d9080d701a40388d5b00b201ac0148c9b053a36042c180a1049609a466b821f1a1d0a76034807100b207c46c284eb015a2c34174873a80d701a40388d5b041e3604035855905d23642107c1550b0601d412582691b1a083c687407184de0c3a035c069087201c4256806b057210bc14e8d8c8573017427d429d993601a402e8c3f00da10846bc83d50b723d9c6878263100e1fe4b188f5d054631f2035c4eb00d210e40388c9b095a2244444880d10aa217c0818d8d00d601b4210829c80d7326c0f885a10b3e01ac2028065053b35e413183d501af4cbc6874071895a039402e814f0aca01d40208d5b1b1a092c1348d0f041e36042178523020501a606b807100d212b46788d7d1b02158421580cf00d7360403c8cf080d301ac63e804b00b200a464d803b01ae33c46be80711b02158421580cf00d2356c02e937f00ba30fca9487b51b1a095c1288d0f0d0234a2035c0d719e201a46ad829f00d508f62d185a1026e03a43cd95f880e3035c67880691ab635f402c8c3f02aa10ec11e8d8d04e252940388c7d01ba315c14e85ab026d0a762d084ad09a235e4a3187d3296908f60aa80cf00b201742d185a104be10b411e8d0f04d201046fa80dd18fa315c025803926f2024416c879b01d204da11ec25f00b200f416c80a10052335c64d821f8932098a06bc0691ab601642cf859d01ae360421d849100aa0b6c6c68f0304d234a4687820f0052326c175936a841f00f42cf859d028a0b64609886681af03840a880691ab6168c2cf80d728ce0104694824b04e23634081933f117d035e2d0843d086236346bc8103117e217ca9d81c91b1101a66be85a10b3e054c1378069098e24e4a1c8d8d087635e406b8cf1037a335c18282b881af09bc49c841b00b2168c2d0859f0b3a035c64d8029095a444c20282e706062184687880704b2087a06bcd7d019e01441378939083601742d0859f0076035c62b840310be1e9c12c814d84fe343a06bc1091b0235f42b081f1014a31bc9618c7c80d335f402e80e101ae03746788c7d18ae05346c0842b00d2083a0a6c09100ba16842cf8c8b1b1207542678cd7060a04ce92c8d7880d301b406e8c5701ae31f404880e119e235f42b0806918de326a034c059187e16842cf8029095a444c37582f70baa35e420287d32aad016602e80691b020164694814d02a604cc6ba823d0496094c1278d8d1a8201c403a80e101ae03746be8cf118fa315c2b088ac847b08f464d803b026635d40a680591a52013c0348d81062e01742d1859f0472206415d826b05f635041878d7d08560a743d9430f8872039449c42fb829a0aec13583170b46167c02c8d290472204411e8c9b007604cc6ba83351ae2013c0348d8100ba54f46be8439222e0efc67842bb862e168c2cf80591a5208e440988070b3a25ac687424d8bf6363211ec14d00b234a418b85a30b3e167407b911326ee0b9c687824d264504ce0a680591a5208f464d80f7026609349bb8d0e847b01a46c0842700b234a418b85a30b3e026c42d88190479053602c8d2900d2360418b85a30b3e356c1288239102621440a68c9b057635d4172c42701350aee6ad80591a52094418b85a30b3e08e44098807029a326c1318d0f257a01a46c0881b1142040c04e8d8c84c7168c2ce82eb043d05360348d811ab60c5c2d1859f00b234a41288239103622840818d8d187e04cc6ba91131c561c1c1a14133862e168c2cf80591a5208e4408804f00d2360402e803f084e1e9c6c281a1035633c4096c0c718ad040e2cf859d04be10bc2fd4059867e35c419c8d5b00d2360418b805d0b3e167402c8d8d04be10bc2fd88c111422154428883706ba0ef41dd82e719e23504889815101c2098c64d804105d6343c13f8c57013635d421884391af235f40288ae8813716842ce849f07e5016619f8d710672356c172814d026604b403a8d7d00b2135c2478d79020603140658c7d0136315a02cc0691b02053409680751afa10ac256805904ce0cfc6b883391ab60d0419e8c3f0b4616842cf859d0ebe169488985bb1936343c175821f100a217c2028d79077a42e40708cf0829b016419c8d5b06820cf418b805d187e168c2ce814d0b4a1a842dd91131a1e326c175821f100e20cc1ae414d86820cf461f86c3029a040c6bc8437190905360a68d7d053b033c06282b919e105361338441222e33c4060829b18f9040e0348d810842014402c83391ab6017461f85a30b3a040c6ba86811c56343c889803d19361ec41759468820701a46c0842100a20c5c02e85a10b3a00fca2b806f106a210c1f9849f06ba358464d40598672356c12b8d0f029a040c61f825b1a82) (q (ReplayFast.packedGroup 6 0x1f840254065800232ec2d1859f02b2119499a8d5b2e2e34a2025c001197651bc2e183510e62356a00bc01719e2214c3f080011976012c6c080651936056404d80cd019e08640358d411afa34a466b801b12de356a04dc03f1086012c6c080011976013402e806f013602dc6a0409b800232ec026805d108600fc037824b009636040328c9b02b2214424b8d7d013631f46fa84431b1a2c0c06d409b809636040328c9b02b2215c3e0885310be00fc07f8d790156037404d40ff8b42167c2014065807e210c0258d8110a61f8442f80011976013402e85a30b42167c075879b00ca01bc07f80b718fa35040488c5701ba04046ad808d086a100c6bc4101800232ec12889351a520a646b84065802e33c442d880d00ca033406380cf1a82315c6be801b1ab6098c0a640ff800232ec026805d00de02dc6a080ff053e35c207fc001197651bc19080db853634a205bc25b04ba0b32025c01719e2210c3ef80011976012c64d80eb093e554a059c4b50de101ae063819118ad012e01f88531086005c678804b19ae01660ca8d8480971f840008cbb009a01742d185a11c4a03c450b84ad096a04843cd8d891af20c5c04b8c7d03c635c44328d29053643bc6a08d8d019a0974037401790a600fc02c80171b02127c0258c9a802f215c3e0806b1afa005c06a80db18fa026ea498c56802f01ac6be815d10b6206404d885310be00fc0008cbb015635e4a4e80171b1102ae421885b000232ec026805d0b3e167421a9187049601bc06280d118fa3504a528c131b1901ae0ae885b1032026c429885f10aa000465d859f0b3a038c21f858b00824db412584ad0bf61bc46c68d790bd24cd4035409b800232ec2cf8427084a10a420e8d811afa36346bc815d01c60a142f4806ba94601a66948d5b1862343a02cc8430fbe000465d80592676326a02cc853007e012e0008cbb009a168c2d0819d0312315c66b809301e21e6a00bc001197601342d185a10386073466b8c7d01e2040a000c0011936085c02c400180b206f466b8151000235d401f85a30b4203b40e28c7d0096025c3cd879f10a61f2c1728d811b0a005c18595591af9005e0008d750b4200fc02c81bd19ae03b40e28c7d0096168c04b879b10a60b946c0801710d2167c25684d10de235e202cc0011aea00fc2d185a119e201ac64d80591b12077c0ea8c7d19ae012c060809701da1e7c3e592f480b3026c0348cf100b230fc2ae8d811b2205543128136813701ac64d806919e200046ba80590b3e12b4098809b1b12157c2ae8d7d1b0236440808d7900a210742b4885f0d661cac6a08d8d04ba328204dc06b193600046ba805d0b3a133c0ea84d91b02335c6bc849f01da0be2035ccf1000235d402c859f005212b40358d89099e077c0ea84d91b0231f466b8d79084e03042b4884d29e101ae02c8029095a03dc0348cf1000235d401f805d187e167c2af855d1afa36046c88d85020255042648d79060e444c39581ab00a210742b48d5b05fa315c42f820f148a031c3d3406980b202ac66b81d31ae201a464d8029016e12b40358d7880d302ac66b81d118fa00046ba80691b02109c678805d013621443fc9630815700046ba80691b02109c67880ab1936127c04d935d265902ae0008d7500d23604213805900ba167c01484ad016631f40ee8d71015602de02c802919e230fc88986eb0baa0bdc11040b380b200a425680011aea01a46c0842719e200fc02e8c3f0b4616842ce804b0182444c17386eb016635e426e84d70baa0bf417b8d0f1ab6095c08540ab89f635e4444885f0ad101a667880011aea00fc02c805d02aa01a4a198cd7015636240ef8c7d0096030404b823c8157055402c806919e200046ba80ab298e35e2055c05d0b42167c20e8d85061635f403194710fed01a667880011aea167c25684cf09a236246bc841d0ad2217c3fb80691b0901ae0008d75083a167c2b4884d19e20744a838c7c80d301740fb8063017a4a9c6be400180d235040008d89039207840e38cf08003035c0008d7d00d636042ad842b00ba1684a9d84af10be222427d406b80d2350402c8c3f02aa01ac67880b719ae02ac64d8125047102de0008d7d00b2168407f80a103a204042568c7d1af252d43e980b6815701ac67880691a8202ac04b8236815703b40358cf1007600046be805d0b4616840558c7d03be362403187f70f36014406bd4b71af102ae0008d7d00d2350405582e880d700046be80590b4616842cf81bd038a335c63e83050096025c6bc80b702021f2c07480f70f3e00ec64d400180d2350402c8439000236040358cf1222e06f41258cd7038a31f40618097016a1f344268809102a07d4694826504c2099c6ad8d0f1b1a098c0a28029193501ae0008d8102aa016461f821f2a2e01a46a080cd000236042cf84d31b221cbc3958d8d1ed649744de82d8800310e414e8001007600e464d8c57029e037c02040018002363421780691a82097414e806b19e2033421c82fb1af20f549958d89298604ac02080d918fa012c20a400180d633c40348d4100b230fc15d80011a520ae46bc80d705f6096c12a8d5b1a1e083469689810c89035e61f859f007600f44de80d71936343c2ed8033068654aa17dc051019a01742d0859f0f4e217c20284af05d336240f081c681af00f406b42b987aa546c2dc82b88003) (ReplayFast.packedGroup 6 0x1a7202cd01d1c3a056c070885900b240c449084c709224054808902508a24dc4755805d834240aa02cc8590f9e407470e80cb00a601947c2805900ba4094755947f1dca06247869559038a3982032c5eb1c3a4074029826f00d210c40328303045e00bc9bb40698f86407470e80cb00a6025c21d901108a201a204bd0150bd6365c029826f088a025c7558303249a383c383869f0b7e2b4a04bd025203a38740658039028e3d0c7ce902b012e063c78640978f9e556414d8e6080d752ac730406990ea3c340c7902a80cb21643e180cb1d5610d421890252022114446180a880bb216406580530836096402c9025028e13d41898e61009e4b5a02cc41b086a10ec80a9011079e11449c140558842109c80a83d52021012e1348054802f09740668a328003016402e8d81016e000465d804b193603ac00b8d750ab225d43f594b7020210846bc4059800232ec0258c9b01d601746c080b712ea1f8c2d085a3000232ec0258c9b01d601ac026879f002e35d402c84392786315c04882f080bb025c0258c9b00b2026c678806518ae031c0348d79000232ec02e85590ae607dc6c487f709760dfa04bc059012e11b463e409ba936016204bc5a10b46000465d804b193603ac035804d00ca315c04880da80d3016400b95171ae901960258c9b000232ec03288690fd6236402c80171aea10e4a5b8d79000232ec25d8d890ae64fc2032c0171aea0164a5b8d7900ca36342118001197616842cf8405097636242b993c280cb016400b8d7501be012c64d800119764084687806510161f6c2e182eb1ab6057c23c40658096326c2d1859d12d6086c69490c51ab5012e00b8d7500b210e42d1859d012e02ac0258c5701be026ca0d83fd1a1e00c4acd892f043a4c7c032404b802e35d404b815900b2012c0348d4100ea363421195171af101a602580171aea01a46c6842301ad01a6055809702b2005c6ba80590872168c2ce80b30fa201a4020806504da204c6878807043902ce05580171aea025c03580590872000465d804d0b46168440c880d00ca038c06c8cf118fa024403487cd0f4203a4acd822d047101a602c80d9295631f2025c0ab012e01ac0008cbb009a0174059881100d2350406487b310aa03fc0258d8c81ff02ac11d4069812e056400b8d7500b210e40008cbb0b3e006c072849728ce09a403440b38156025c03580011976013402e859f0b3a22fc3d380c7019233c46a08491049902ae00b8d75012e056402c824b092e350412d825d04aa356c6c68d0f0b7a2b4a04bc059002e35d40008cbb1b0202dc6c295171af2108404b81a110d233c43f58e250155026e06f843902b23fb4020405980b201ae01d803900d6326a02ccd7d021633c406780171aea000465d805d0b4201646c4855f03ee1fdc42f93d701ad016602c81d90135016604d8d7d000232ec63e8059193603ac081809118ae06646c2409b99ae04840498c57025a1f5c3f7810b19e2000465d8d7d002e35d404d8d81087618ac35486b51b0a06aca5b8c9b1af24cb420f80b3094603fc25d887b1b1244fc861856b0a1e3eb40b68d5b077a583a096c10b19e2000465d80f11afa033c04d8d81002e35d4026805d0fc650a43be84ad24b236446bc872f083e356c1aa87b08243042c6788001197603c402685a30b421e7c3d187f90fc61fcc3be810b19e2000465d80f11afa017431586b50c5a018c0b4816b22462104287410b802e35d404d8d81087635f40008cbb009a01742d185a102ba042c66b80f10242315c01c80cb01261e7c0968c7d01aa010412587b1083e035a096c001197603c40814121834a3612085c0171aea026c6c0843b000232ec08584ad26da15dc6c484bb01ad042e0008cbb002e35d40c48c9b1afa035c059c5a10b3e184a04dc09b19e235f40598c9b000232ec08580f1052d042e6be809b19e202cc64d80b7021606241578cd68217000465d804d0b4616844ba87e30f3e00e41504103818a000465d804d021502ce00b8d75000232ec05981028217168c2d092268207040c6c48001197603ac01d804d0b46168446c87e30f3e36140d28c570122024c63e81d919ad040e000893f1975040602e8a94816f005c6ba8001197602ce25684b50265026e6be8561019e10ac00b8d75000232ec02e81f70fee217c06b80978b42167c25a8404802f16842ce8017016e360421382e507e2326c04d80b71b02005c6c282e51936000465d859f032a335c07881a119e202cc6bc80970ab202b418b81ab025a51f2059d48726e602ca04bc017016e36041728c9b0b4236140008cbb032a335c078803f009a168c4fe8ec118fa315c04b80db8f3e350a05bc0db1afa02dc67880e3254e361205bc0b71ab61cbc6c840b781b635f41e080b71a81036e00b803f000232ec026805d0b42167c2ce842507e211446c28c5701b6356c0d28cf1019e36443958d8d04be53ba07fc0011976033c2d0859f095a316ca598d790abe132c6c440db8b42167400b842507e2114462b8d8501b6069467840db8506033c2d0859d002e10941f8845118ae00fc0008cbb009a01742cf94ef04ba09640a68d40816f1acc6c840ab832a335a04dcd7d08a201ae62b81ab1b09012e3958d90802f216c429884310321f243ef8017083601b42138425085236046be8d8d0096326c03280d901be31f4a558c568097))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc7a48fe702920f047de80070dd61ba48898eab01820454a3991d501da52540e98f0c800f05540998f49004640bc23f8211099a40747308e1d0122322a002c06902663d240118005205d000e03481331e92008c8178003000b157c2ae901d205640940aa830a800701a40998f49000640940aa8005219a4d942849353083610ec21f8443202a404480e903100a200fc06780db014205a4786943d16de0974129810a800b000c812815500d204cc7a4806b086a531c38380050e6243cc39280b51fce404480e8149078210943ff8fbd08a2133470e4005800640940998f49018201aca63843502aa40c494180c922263aac01d814303ee1fe43fd8dc10fae03dc1ea9011085240aca67818d0afa0014003805f1f3a4074a48810f067238748ea8261227103de03494a680d704cc7a480c1000640940aa8069202a014407b901d083e01ac01480a1026e05a47558f0d006207dc3ff803b16de1fdc3fe94cf1cc2217c43b94c9049611bc80883cf08a2100c70e85f52272110c818406ba02a107c03540c984be094c064406b82663d2406081550a0a1c1c06d87310e4a3f9c0a483c103ee3ef43fb94a5099a1f240358e1c81b704cc7a4928322263aac0a181f701b61fea07bc1331e92030400190250afa02d4818842301ee050c0b48eab2506444a05ac155026602d47a440f78006409403481331e9207dc3fd80f7005202840a740f782aa04cc7a480b501b740c494191131d5600ec9e6818d01933f9c19c8f9c8183033c060901c800704cc7a4814b09d601a4011902f0192585492c9015084212bc7708889111e217c43b840708020f34a0d800320390326014806fa56e444a034cd9700de032480a84dd09ae036c0349615222603dc37583070e6d01a6011902f02663d2403790250aba01a45c940db81fe03260998f4900de40940a58023205e1574256842109f6222442f8cb7080240441e68145095a01bc812842102663d240a58023205e157427d888910be101c20083cd196e404444788770007033c001846f0bea5304818406f89a2405426484d3095a04cc7a48023205e036c0a680c90abe4074815843f026a02a40378423083a40c480883fd0c1e3eba037c15502663d240379031016b1cc403a920280df10fc028815502663d246cb806f1fce049400d8eab00ce097465090dd0f923c2c05a81dd1cc101be12f805102663d2403783c110d23ef420380e528ce17447ce414d826a05a2064c1331e92032480e80c1019240740aa81331e9205b403484d1202a134c26480db1e1a2dbc0a68e6082db04cc7a481d11cc240ac0ca819907ed032625684d10192405206dcd97007600f406d8eaa80d304cc7a480691d56050c011816d0b2e134480a901d095a03260998f49004640bc03187f710be53ac06494b480d305b480e80230266165c2689015083e014426484d31e92033c2ca85591b2e03dc1839113035604d47f382fd1c3a05a47c2803900d105b6099802302a204d4333416982aa04cc7a48d970292050c7f381251d5505462be902a829f04cc0da414d81b2464414581f704960fd43fe8dd320610516a0d901c8183031c0608e1d0156398203cc0cf085601e209cc2b3040104ce0e28e6101af035c815412da782585207fd4b72029035e0d286591c39032680883cd299101c60d28e1c80c31f3ca5540238392008a02ad4b72c29008e7a480d700c2156401190252416015406481d503c23c3480381df02a6052c02f8e61077e3ef4137807101ca01d449c9011206210cc01f92f50f9a06344c48f9d04b20ce44578f848047077c0ea8f0d02aa3d2406b8e6101fe40540118eab0076050c07680c903c2401c1df8fbd0036407420f95590f9a1f6408782e724721cc419c9031031a3e7207fc15500c2156407f9426824310d438e800906620f74208406181fe3d2406481d51e1a077c7308b6f02863aac030802882173984081cf9d05363ef2011c0ff1b2e03dc0f08029200e0c5c63c910b222628b47ce82e7060640443988f85206216c4011409b9fce095c04d41018ce603ca07fcf4901ae12b426784d909b6409480a814b00a2108407f8eab007604047f3810b02061c9c27b888b06b2511204dc09b1f09042e812842100a23d240a58559241648147f38eab0076409458680e52062097c3d992cf10aa5854af093ff0b5a19cc2ff41039dae5852080c0ff1d56133c81284d9202a10847a484ad01ae07540f08f0d200e01e407683bf24163ef40389615264d03fe26d84d51b2e03dc18380c881b73e1417e911281af03040ef8e60819307846614055884e10bc2108055202240c480a8e672a122c343008474816f03c402680cf26f502ce0798592815702cc32b87dd202a02ac033828d1f0a095406988711f9211d40649010816702ac03380d31b2e0a440599011016e40c48cd825d0fba3f2423a9015019340942ac81fd1e9203340a589d2816f02ac03380d3088209b4b2483ad227215647a48139019a0f040fb8fe70ff2057c0ab81530fae3aacb0a83231dc902ce21c8871233618d42de94988157034c13f8f85275e0af414d903110e21f747ce9011202a081ca9b931f270102a62ac80cd03063ef204dcfe71b2e094412d825f1f3a3ef43409030812f025c2b9901d085a1cc4818409782be14242658731202a108c818406984ae533a032c66b0546) (ReplayFast.packedGroup 6 0xc8248ee5000a3aac075813b007601344ba87e30fce1f5c018915f006e58540884037887200da018c001204a000c77280051d5603ac09d84f30221007e0038001003e405401881cd241500de125809b02b60102018c001204a000c77284b501b2156400080051d56000c7728023825a4c9200fc0070ab200040e689fd2415001e0009025003e405421080051d56001c0018ee501d630b200fc001000a001c02a801780063b9400293251d55001e000902500063b940028eab01d604ec02684ad096a405400b81110fb6007ca2b8006803f000c77280051d5603ac09d801702221f7c4498001204a01b427e4017800240940018ee5096a4054256800524b25852000c0031dca001475580eb02763654000800f0ab2005c7a480c1003e51cc0fb87f70ff21f843eb88d928de170c24186e505920d4c9e58fe7104a1cc417682592061007e00780171e9203042ac80031dca0014755813b00760134a67801f02a2407200fc00f002e3d24060855900063b940028eab0276107c2169015206207dc3fb87e111b251bc2568036802f07f4007c0031dca005c81780631e1a007c007901d000a3aac075813b00463d24088932526521f543ed84bb0f921f8480a843500623f9c778831f200e3e740e582db12463982031c0051d56000c772800f203a007c00b902f00463d240df8e61018a505c80a84350382401c075813b02224ca43ed831d00623f9a011c0eb019e157ca394017803e001475580031dca008c03680631e9201a499483551fce1cc4818801704a6040a034c0631e92007c0028eab1cc201a478681db00d501be7c88e1c80d73d2400f80051d56000c77290071e1631e4398903104b23e1413f8f6f1c3901a64ac932c80c7018c00f80031dca001475580eb0276073473081c31e1a4cf497a4063801e407406780631e91008e0118063003e003c80e80031dca001475580eb027601343db841f24264052031c00f203a031402cc1cd1cc1008e007901d1e92033c00f80031dca001475580eb009a5a4c20f842d084a40548189011099643ca00fc00f203a000c77280051d5604ec026801f0116106c21d84350886404480a903109361284815805911b251bc25f83170046018c0c78f0d034a387408b825904a63e144578f9c80c7003c7a4831720624054808901d00063b940028eab027600ec0268d950002018c7ce88af1f0a096413a852480c704ec01d804d04a62c0c29287d704ea4a342e14059a06240740018ee5000a3aac09d803b0fc61f9c3eb80231e8631047ce8f85041a170c173822e8097069402c4023819e032c0388f48803f003c80e80031dca001475580eb0276007c9b684ad02461f9c018802325bd00c60018ee5000a3aac09d803b009a014c3988067206203442168bec80470b9c0018ee5000a3aac09d803b009a3f9c8ea804b00ce034412d915f29ce10b4808809d2061007e815801f1e1a003c80e8f49019e066470e8023006231e40ed900680bb107c0c04031801e40740018ee5000a3aac075813b007601340af8fad0e62025c1a584ad2062405409187e722be0604125825d1cc237d47de4023801e40740018ee5000a3aac09d902f0abe018c63787f71cc21f840eb88d928de401c256831d0061007e002816303623d240028eab001e407406780031dca03ac09d803b003e12b409194b30fce157c3e7902f09964054aac8c7f1cc2092c0698502803f001475580031dca3eb400f95a5240a09fc8ea401f80063b947a48fe7077a008a007c005087e003c00f81f1008f4fc40d840319f5a3f9a00fd49b1e91003e00785752055003e3b480471f5d001602e8004800f49648084005800e000c7728f49000a3c340078559018251f418b801f2055003e7a4800f000a3c3481581ab1c3a01a4812920b00063b946cb806b095a12d480a841708661c0c208803107ba0c1c7f3873b07822c347de406b800638fc772406980065554772400f800e003c2b5902a801f05640018ee51e9204f4007902b032a06ac7868e1d018e287c0fb84ad0ff22bf41858dc1202226cc80e400fa0563d240548159000e000c772813d1b2e06541a58f0d202a003c2848afd0616106c2219011203a40c401f82751f0a01ac7f3825f07820ef405b8fbd200e0c7c14c8f9c801f3d240018ee5032a3c342568e250fc606ac6e0945d1c39001e7a480031dca40bc00385590abe157480e902b204a10fc0ca81590a123c342569305001e3982003cf49205e001c81580031dca04f402681951e1a06ac70e8039018e287c0fb8c4528fa12b43fd87fd202a01a43da80031dca01346cb80372062097c1898fe71f0a01ae311937680d300dc8188429085a4044a8b901c806f0c5c0018ee50e6243bc01b4023863e401c48c8f9c800f000c82490251e92000c772813d00fe38947868005832a40aa001c069000600a4003806e800701ac75581331e92001c812814b000a000c0118e612c621e74a394023804604cc0018005000e02442cb8b92812304cc05592c280d704cc02fc0c11e91001e002800300d204cc7a48155000e00a405081371d563c34074814316de51cc73080cf019a077480e8fbd200e006c63c4007800a000c00385051725001e002806902663d246cb800706721cc402b872906c23e7481880bd0242444c0278253202a3aac211803b0ec1001e38380050006)) (q (ReplayFast.packedGroup 6 0x14a2090c0152b9a49e43cc40898e32022428e8119802a1d34b7181208113048c04486d50e461c643a6860502ee062c08c81b30512084c132883f1fca0a940f44119802a048c04481770a5a18fc0c586d502b6068c0fe81192bd61e641128048824700543a685530a92148431a8798824318d404b41198a9652bc109403585c20e1c1c4844b089a0b8c01a4089a4f2005439187190e9a181404480970f3205dc0fe81b4822f045c76f813b1d49045e0a090f4821f10248e5405d896a0172045c55b028212cc7848de11c310226044872d0a5102263cb80890116020423b408b81121a64391805701b2022c36b832f065a0a9a045c08900ae038c06c80df06ca1a1434c87970f1a1d34391872f09e2022c19b82ad054d022e24a851f2d49022634c87970f1a1c64391872d011610e42e08089021e4d1c08b410f8e9a380429086c0811300542f787990872170434286990112443408740898d1a1a640448290822f1d3436040898d325914044808b06d606bcaf8818a82270d840898395257904562ab8f888227044c184877702260c246af81150a120af432b866b11ad04561b0811306121c6c3c687070cae1bac39c84f10d2a067414a411386c20e54715405d80ba4e3479b410f87660aa202dc3b322a2090c02d8173017642fa010c4ed0a7a0082086c4690bee19e2063c1b9018e0ef41e08fb2821741bc3c09038820f14741d8410382aa1a6a034c4830dc201a207fc59b285503de48187a912c503ce0b89636800b001458c40e98e864244945880081b720ec06040d78116041a069c04d062501f63cb807c81931c1430f40c783723f741df8fa6807701041b5841b05ce00ea062c6eb05e61692042c60b0112021433790790ba6102c1228034818313fc04140bd827600ea05bc6eb256e1a4c50c403b809a00ec51a40af87ea1a8a01cc039007602bc6fb80b7035e3aaa05bc03b1d7202be05b8039017a00f470480af04fa000205bc0b7017b06a400040b7807200f401f8e291c1231b4512830315a64ddc05b85bf01fa1c144f340b7895a444c92c8912816b0c546fe40af8072019c0578e1501660f0470240b3833e0002057c06703520674a2340ab91ee241493340a98f2e00cc39d409d85ba590a04bc57f0f31024638190de80e3055cade403383fa00ca032c4192c7100ce3cb807d08e611c402b80ad00ca185c30386670a221afc01940658f2e01f4239847100ae199c05685110d7e0194137809d0067152401940658f2e01f4239847100ae199c29d80ad0122025c0ec81df0f2e182405786bf0ab228dc75c80a91ec23b1407591c31e9e01c4329806481531e5c83e879700fa117c2ac88f501da50d40548ef71faa415406694b7296612d483140a9885e02a47698fc3185a52dc25a8fc68153097406680a920ad025e3cb809100fa11cc2388057015a02bc0558096815f00ec01f81791d6252dc02240ab8f2e01f4239847100ae199c0a981e121c2456204bc0ad0f2e420c0568797012e097412c82531ee631547c74097815a02bc51b879700fa20ec2ac8673012e395405480ab082e1724a07842f08524142057c04d1c8102ae0568e55146e156414389a320fa589c5c040a98ce652dc03882870b5a3b249784097946e3d8471e8f311c9610bc06194d7170230aca5b85f08123055c3cb81fd00fa11cc238851108f2383c02b80ad0122025c333409d808a1e5c35f883b08e210441ed85f2813704bc01a409182ae1594ade8090812f19ac35f8511189200cc1378265013500ce9268097036600cc31a80af089d00ce335803327be0af404dd6792cc9025e0ec81db23090246304852e811f48243cb85070a0a15f42c080e7011e14cc5cb84eb05865b245b28bc122c22ec2047c08f0b02039c41d85331a79023e2c080e70ad654445e7407d80fa1662041c1fd0a9a02ca03fc5710ad615b42b7807da02603ca03dd27716ad01c69d895e10d4501be24983e080a301440278f9e80db1b147dc406b8dd601ea034c747203d018e3a6807c804b18e401240618e0a1e2202fc3a524f901661b69066803f1be400f4055876605ea025c83b02c900de169810c80630e541f24023810a023a00fc3a5208d005e31f8118800f06c41c281ba800b14fc58b400388860232000c00700be000400180052092035c02c4005800e02f400080031dca00147559325205658540d28e1d019640742c293c0800f000481280031dca001475580eb000e007c7308023241640ac00b84ed034a38744ba80610fcd005e0018ee5000a3aac075813b0222000481280031dca005c25a9015095a008c80e842b000a3aac09d803b009a365c3ed915f00623f9c089825104b6097c7c28f9d1f7a40c42ee8083050242242d3403180063b9402680051d5600ec09d8001204a008c80e842b0fb6457c3ea87e1002e12d480a84ad000e40ac905804b00ce097412790311f3a30f48774023800e1564000902500063b940028eab004600dc80a801f1cc2001c2ac80031dca001475580eb006201547a495530faa3b040374055800e156401b901508664f7201bc01f1cc2001c2ac8001204a000c77280051d56108425a8c7b205e005c018c45f000240940028eab2c2a127c21c93c3205611dc99980e321a60e140d84023a05e41242ae8f4901c6008a00fc001204a001c00f902f0ab6407406c855d1e92) (q (ReplayFast.packedGroup 6 0x41ca070d1052b120daa046c6570e621cbc35180e1011a19ac92141418e5e1c747be81318e5e003c00990cd0e5e003c00981a30e621c740e5815d03e2069c0989365073a0d3c020918706d610fc21d8333076e50542f38b6721262d82098c72f0a2210fc21d94151d7504ae8ac81cb2cc5049e3cb8ff700ce0f047b48203040a0fd4660403582fe00d208fd317258d02f61a880bd00ed043e29f80b30c6e240cb92410b8166382a07ed4b70e261e1a07dc6e901121cdc307820081e3227c47e86aa81df0b148c640e5821641ca011c7030c16008c39940698b3a01a206fc3ef24b2498a06cc6a9252d034629493c32a99032e37486bf0b82251430791f708761cd4476926d05e9030e4c191da817f14fc2a0819c817b49fc1e2827703e6082a059d1450f521aaa056c6df0db6294a04bc7210755022e36e8b5681131ce40038732810b0e5400040798dd2183c50c4077859255e203ac11304010036009800d20f901767778dfb1dd500fe3398201000100362ac8705001a047c256814100ba07c4b988c7300ea1cec39986eb18ce4254219847720ae03640728081007e0c5c038857b1d7101d600684ad161a019c066964901b239dc1df904303b601e202ec0751ed21564006811f00ee038413889c3039a2c341d6843720ca39dc02e907280ef00340a084ad00ce01dc2f490730ab6034484081cd038639dc03cd3031e4101de006811f23da3fdc0e7907a80eb003408f8705095a1cec39986c50dd6319c35e86e9212a3da40e681c3039e01d401fc141009a420c82b8e771e42019c217803f018603c412e922280eb056c0a0811f00a648e420d8433062e0d34093910d0fce1fac44984f900ea420c82b8e771f16096423e40759d6a067c80c400d801a021477c812b02623da403a8ff7023a38e477c84ad03c2074c472807680eb02147b4907d0296003477c8135025612b42a594af24724f847c58fa500ce420c01e804f019a44dc63981e12e5d003604287051df204d409586eb0e6641f47b4814b00f2003403a80df01b2019c71a8e77077e410c0f08c73115901e67b4907d095a5cc403c9072810b3be4098812b026a07240de81c5010a12b483e90811e4239dc839855b2ab21f34059888d1d72051c87f40858e0a12b4071800d023a018c36186e909be399c03bd07d1e423ae407690572c4e109c99340638e6e17a4399400d8dd618649238736800f1c8c38c808900c60214006872f000e154c1ca84f1015a1b5c0dd81b505ae02c403b810f0a21001e044839500c60214006874d0e32041c28b82f501f6001c04b82010cae02f41484063801a02241b0874d0e321c8c031808b020e0e543698009017e1b5428f96030efe42cc06583030d1206c2065c3952cb2439205fc7190112018c006808b020e5572045c36706d20e540c5808b270a088cab990e5017e06dc723916c817f064414c838b2d59018e042800d01121c643978395017e55d403184f0817f0224042871904021d340838634817b1a1c364401183d2079c15280bb04260042056c74d060203f4183848d09e1025e38c96e2810b0224397800d06c202b42a487230e321d34042965f001255cc8b982a52d09022e0c5938504464d1c8728cdd0a5900463a680bf002102162a4818a80cb088433e402b962a074400ad261157900360068015224e49e4044800d002a062c0158639072a49ca015c0890e32003400a95750e9a062c0158011044e1c8c1b48367270a1904017872f0e5a014c045808500c9022e2c78224802b022438c8015007714841d840158a92154c10081cd039e1d340459182801b022438c8107012e00342a981cf039a460c00a400d81121c64083858700761c640448107012e0034aae40978e9a49e400a808b8d0e1a3a01dc74d0d8211d2006c72d0e461c6404481a70e9a06841b0848d0012147c397836706d20d84173850b075a07ec0d2841b022e025c04580bd001a032c8118ea5202e0974068803a801b3a0475e800d1bf1032e25980ef25be3a1a05ecfb71e0203bc768408b8116156c05e8fb68117405c0458edc817b045c068855b20463b7c752825d0075025e7718e1b205a3aa47dd901b0196097405e4015802a025a115c0150455059e00a8166800f0054003422f802a599a116c0152df9016600a8058844b005477e4221802a2e1210fc01517ad086e00a8c068433005439e4217802a307a108c01523dd083e00a91b0841b00548d24207802a34f2100c0150f3107de00a8c2283eb00544fc41df802a27da0ecc015154d075e00a8aec83ab005459041d1802a2e920e3c01514d5070600a8c0e837f005459b41b9802a29520d5c015167d067600a8bf48333005460c4195802a2bd20c7c0151511063600a8c26831300546174181802a2b220bdc015168d05e600a8bfc82e700545e3416d802a2d520b4c0151795059600a8bce82b300545d84157802a292a0aac015152d054e00a8a7682a3005453f414f802a2a420a6c0150a71052600a8b64828b005452f413d802a305209dc015178104ce00a8c02825f00545a6412d802a2f92092c01517a5048e00a8a72824300545964119802a2e5a044c1770e9a1c64391872d0c0a022434895cd02420464297844b089a0b7c04085ef08ee3d5c0298f8c82331cb438c80890e9a1a4409081230a320462091c1772b9a0d1404085ef08ee) (ReplayFast.packedGroup 6 0x45c01b408d80ce045c0c1408ba45600ba02bd3490676182c02b808c804300bc2318559006d00660b2800b8032002c9e2802f210e154c0c281d102b2008408c4019a4f2002c00c81c1278a0674116802f08c6075c04581aa8033002c9e2801903a214f40c2408b873e035200cc181005e0064005839f01c20352005d3c50016025203dc44902b100be0178148806f532c8394031872a00c2017c037005e2d9a01bc037044a01ec1db8aaa80f700dc0e98225047a01ec2aa8b5880f70e745ab83a9075e2c1201bd3d5160a19243a591e316ba4f1493c83b916b22d6c243853d0eb203c405988f711e245d444288d310fa44fc462862f0c4e448c555807b14b200dc5ab8b610dba03b203dc6490e821b7c16595c122de2d82017d5af012201ec29d802f01822d642a18b5a80f701ec048811716b501ee03d8b610dea05249328b5680f7022c02a8b5900f60522048cb050742024206bc6dd0dee120c2a080d6812302445ac80c181162d5c060805516c103060a48b050cca1712048c0910a822d72048c14916ae1bdcb65877481172aac582814901161c3a018c1bd03160a441149273006203bc38285030122092412680c103c6077482640918dd6095c10581db0a2202420bad4cb01c240ea09fd6790499024639c80911c5904de1b082d32bb6044a070c0e103090046375874d06c2002417f801082632e4c2318b56823b568ca44852e822f1524017c1fd005d040ea5384130f8900beb2f8241005e14cc081874d02ee57340f481e70d861b5436582a50426045cab9811d0c86164409f8592822f05dc29981b3051206d2081c74d02ea14cc0bb95cd0d861b543658117026e16440988102826f05d40178131026e04fe13381ce8263001c53041178b2a164c21f81030766066c1218a1a81cb069c1ec40d5829a532c072409382620632030c18b055500b60f4802d034a06840d3814d0a1601848008f071db6045c70b84b31bc1018601681e9034e4012016d04103d207f401681e903de03547878ee7095a068c70f80612066024c81c969113fa1382049c093046a524481e87c1001e1f947f4813f1279068e0d19002805b580c0f48ee718c23c3c285802d04aa12cc25d903d294e40d212ad0030346067c70f8ead01261d3a10ec20304a602a20b5c75d11ee21f42524145a1164d242ee833b28164e2209cc1770299013e027804d1d9d04462a6804a821b06ac6f98b0481db1bec1c040cdae4220b43d492988187192423196770186114c22c82b5027101de861912304ee09e43148621256a234c423882d059e0e7c3a08351217a05f403b9309124e0f0c06680ed04aa05ac3f887f50fe61f6440488230222087415b8145021a4c5c8af804f064904e62148138821304240b180a5029a06ca141c21500490a06118820a803f08c400f40c1acc60302093c127018101e603c80c081a3034406040ef81de0302065c0cb0181044e08980c084f714a406040338066030203ec07d018102be05780c0815302a406040b7816e0302047c08f018109d653d80c082cf19cc0b340838ce6020a035c06b0181027e04f80c080930124060426d90760302134c6730d2d099e339968a84c7404c06042619fc6030212fcc330181097616180c084b718240604259928a030200bc0170181095e20680c084a70fd40604045808a0302128d19b0181093eb4c80c0849b5994060424b8c760302122cd03018108fe31a80c0820b0414060423daa22030211dd4a9018108e692180c0846f264406042278b820302112c6690181088e8e780c08417475c06042018d7e03020f9d185018107b630780c083cb19cc10041db8c0e03020e9c78d0181073e3cb80c0839b1a5406041cb8d2603020e4c68b0181071634180c0838719ac06041bd8cae03020ddc653018106de30b80c083231854060418b857a03020bfc699018105a623980c082bb0afc060415b8d460302085c53f021505566d98e308297156448841478f1e5d0a05bc361016d01be225806e812b3a641db878f0a9e0252074c3a3108903060608b9481b31c4c85d40d781561d0407488e111e20362060c147175e03040a580d702d218dc5e6414b828e2ebc0b4848502961c3436e93bf0a764a6c1f5414b958e05a406b895b278a2e8a0a3d27901ae2f340b480c10dba1d5c47890c321220e8493096eb229e15045e28ba300aa2b1a0a2c4832795035ead78b1e81832ee48f180c102d21b7406b8145028e14cc0bb963303ca2c7c1d095810ea62f120a3c169028e07f4ac4814b163e2e8cae886b8829712745f9414782d249dc5d741459772035c8f180c102d2194430d8621257656244788b0f07421dca06bc27b23c603040fe80d70766051206bc1fd0a6615240bb85930b2a10fc06b819a818305a4ad78ac7028e09ec5a9895b0182302a0a3c1690dba1c3c58f414582d21b7460e8b8b090a4a044e39605213e2f3202dc54d03fa0ecc02d4041a6920c9c305823f02520cec020414188922d9a091c155024605449778144826317b40fb412b82f60e840c4405b85a60b4409a871322a2016c132835f03da13a427180b9230d038e36286cd0c861172070c4630291023638393491c0657148f38578801f07f400780e32e6a003c21f80e302ba438400d812a801f1cbc0468013001d02360a0808d0e5e04c40ae936501c2003c0d3904322b6)))) (q (q (ReplayFast.packedGroup 6 0x1c74001815f087614240659286806f00bca0a8197000100b61dc82248047081410e4021832214140544019a23e00ba005c6e92d85000e00c95af006e00840058003007e008c0c781b902a6045c1d080a502a1008e01f8023004200b4001804b00aa008c00581e5016501561d0811700aa067401786f7225a241c45b8905072a192c82785eb125e020496a8069042a4acc0eb40558742045c1038090809705ec0df8117021900fe00181d5000600dc0e3803f03fa0084134804b08be036c38280030cc6008c1fc806511a24244ac38af3030100fe0108003006e002c046818e806f0084005802d0006017cac48037022e05ec095803f24b603cc0bc403780be5624010802d000600dc0d581c120e212740ce403780be562401680210006121403d8055040e01b4001802d0042017cac4848500f600dc02ac02d00be562400181d5090a1b941d082cb0d76015402d407b8dca05ec10c90710596212c0bc80550319017e02f80030301017e331948b00470064005808b022e085c03d95af004600b4001805f03b206ac0dc95870df20b2424286e5120a4a74417897b163a5c84097823126c5017ead7800300f60834045811700460ad4010800b041e024c0ab80a7095a028c1e0805e814f05440a980a58a86048a051c023000601ec04981572b0e242c3d68907114e1be4016808b022e0544242820f2b5e083400581fd0222117c331930d0d760f1433c86d9069e17ac0b34093800601ec04980e90301024e0169071000601ec011820f056a00841e0805f030102463b1802e80bf198c053805e811701ecad78023056a0084005802d000606240bd8195031e198c107835101d2017c83880a680f756bc010800b00060ecc03d81e5025605d203dd5af000601ec00c83a103a90066ad78003003101eead78003003256bc011802d000601ec0e3907103a901ee00182b10766564c02d8117001608ac016849d033a081c045405b893a086a011c0032ae2006401189052b0e06040058395007e000cab8801900462414331811700f6016c37b82070ee1008e1ca800b007e0ac401181fd072a0ecc1b080c680f7045cab8802d0006016c0ce81bf040e01b601783a10ec5008e42e83950562000c9d1813b00060e54158802f27461bac010800b005a0fb488f92d50bd619dc10a828f014a02c403d81fd1a260794049802300d901eeab88003072a00649d18221005e1bac010800b00f6079404992050047008c288407b822e01ec22b886b2122561c0c0408183ee045c09e4037837e37cc0174021800602441b68019006e002c2ac81e5029a008201bc003005a02440bb83a1001615640f2802f01c2532c0ba803715760744acb855103060ecc03380e5004a510c795826b019202042814091800656bc0ea4085890a1dba005c00327aa002a041c6270c5e0b2c1d08e6d06e901061038164807356bc090402d8232000e01c804100062ecc3318649005a595c47c88f1114e4244ac38abf2b120ecc58b83a10ea645bc5d6402d8dba2e42001c0410122021453686df014623c447b802d03fa1d040a38b99004e00042428bc307222c8c16580030202020c6ee8ba72796584c56595031791000e59182cb173221f427584a307c6000c565929d168a2f22001c0031792178424e8ba680070eccac99349028a091c19d800302522812042c091005a051c04240a38c921d745cc4091812214ec119802e812300b405183b32b5e07f404895c903d204a40a280f70169024601680a3076656bc331864902c60244469890322de127405a4091a1421ea4b2b86ad01220e841bb40b5a1b62c543768ba0814756bc1b7802c81233674589402dab5e1924048875911e2424447c88a7005a028c331810f2b0e0b5454c40a3808200b45914095a6922a62048d5af008200b401c8b49005e0014119402d808200fc1ca8041005a299431b8a6c805b4d3c47890c3059601040f2803f007200b402b922f01220d445658637158102469a788fd0f5a23dc41388f910da1b7c17783c503e200bc084970d10e6118caa78ac080af0e84451402d8766015c1d980910c6e0ffc0168bc9269e23c40a086490e8254141b88655173100b631b89cf269e23dc413892711fa1eb447890c3227e23e4453886d05961b7c1ba817d245e410c31781630186069c0d781ad118a3d347108eaf174e3c9c09a8171212e14ec0164091a69e23e445386df0c922ef433183a122de1d4c5db404180721d049ea8091012a028c8f18a6516321b7c9a782cb11ee0ee49e28b9d090e585cae08ac1176e010447140a3a3c62ea204ac02f08c619242ac94cb00720534b5b853b01aa23cc1df81831f9902461ca80010e021e3c01c8091005e04c42318ba901464a02048c39500021e3c01c814d2996406201cd2790072045c046c395007d00e608b803927aa0e4401f4039822e49e401f808d0122069c01c4091805e118c08b9633095621cc7f58c71173900e608b927903ca00bc0468463007200fc0bb850b0c9206bc0d68131012a0244059c18300cd025622f8e891bee493c74993b502d5024615982b1005e1184233846308be024475b8e0507820efc0a18e151c42533c139804d01690246158802f08ce11449ac8f251e264ec4a96865b0525023608b9279007e07940bb850b011a0ad401b81af035a024478d935b1c5d024608b94ca806f) (q (ReplayFast.packedGroup 6 0x11c90c802e8037017c4ad9571000600b402f92bb11ee21f436e96df07c6089c028800fa45200ba006d5af001a018c007802f00be00b40098f79002d003e00680630e0a1ba4017800300be1d04965824511ee004c036806900d61b7424296d6801b1c1428581770c3e00bcad7805f259623c486188f7104e006c016806d00d2015402b86af00ee4a3a004d2cb11e200248488f4700da0e7c034400991e24244729806d002601c44ad80688003000c0078009005a0004033814d001900de02f80850106071a00cd5af00b100262a8800901320064024826325fa094200cc0030e0e1ba40f6803704e900260078009256e0062004c003001e012c0f085510012433404c8707250607b4129811b00b5026600c800e8097003c2a8858d0033000c0de81c304c6062c128813f08824fc41118f3f192500160018005039e00b438a872d0e3e076c0c881b70e5607340e581c5072a08241d681371cfa239c09f4005800600140f680a4800b000c0258005039e076c0f685eb2b5e02645c892bb11f223c445b9091026e006428d8ac2813356bc09e81990356199437a83a12256241c45b80191721012e0018005039e00b40ed801d2b5e000c0e7802d005e04dc0018059252a00c404d401dab5e043a002c0030bd607b40ed8005039e00b429f95af021e00740a78b1d01060e84042812c803b000c0ed85eb03da001400185eb039e00b429f9167120e22f44748231049a012c3968191036e1cac0e681cb038a0eb409f80b903ba333c73e8253035a0582002c003039e56bc00e83a103562c7405680050ece2dea00ed5af005a02c40ef81f5027a06640a881ab0cca1bd445d914f10f21b8c16590a30d764c3c481890b261a0f4407a885d104e42843d685b506ea026400e80af017902c65d680b1229e4b94310890314fa42dc59e40b18dea199492f92e525cd02be09e819902a21bd4ad781ab005e0b2c1d09408814f0ec411f406780ce003a052c063004e005a051c75111f1026e285821f090a0492030c09b068d0166106805900c1003e001818b001d006e00d8e968083006c02040578036015a050c01b01f501d600d80748127006c07f40918036052a013c01b004d016600d8058811b006c526408b80362a6a040c01b237101ee00d8b3880e3006c5d3406f803629e2036c01b159501ae00d8bc880d3006c59140678036155a032c01b15c5018e00d8bb280c3006c0b6405f8036059202ac01b14d9014e00d8a5680a3006c5a740478036301200bc01b1785004e00d8b98801f00b402980131e56000c007819127e207240ed81c32c92373400181c304763cac05b8048801f000c009800f04b6383c02a401380a2014c0018201005a05dc02f95970a02004c064848d002e16a4398883901c6011a02fc0032d7a098a02dd2bd05a618344b4834880ab55740a64053801e069c0004051829a003e0168051001e014c23b81fb18e60c6400040538036000c0c88433087e383c8648114801f006c0288003005a5ccc0fc81fb015e094c007805521021cec63080530e0a036403585ee80ab00b4b99800303f207ec057805100aa0574281405580360452007cf75001e383a028c003005a05dcb1993610a5a1b0c36586390c7e014411c973304be098413883ac80a300b4b5e806318e5013e11b8b1c807f1204b77914d0bd623dc75087c4805b000c016803f15e600c201fc02d0006044cad78b191726061436e803f0e1e2b02025c1c300c100b60c2801b009656bc5c986dd005a013c5a48a5115422ccc9a183a30df2120c30e404f805a2e4c36e804b007e1c3c56d9071148500fe00d8b9315ee256c5ff402d80361d040258003172608dc027803f15162ffc0168c28807f1b741d0803f00aa1d4a027d5af1631012ead78a6516322e4c001804b046e061436e813500a218c402780fd044d014616583a125721bd45db404b800656bc5c98051009605ec0ca818f041e1be41a886e500b605dcacb816f0d8e062c141405b80362e4c37286f92b5e04ac0bd96250381012ead78b191726014436e870f0096290a02ac651005d014600d80032b5e06245a48af715163a5c1cf804f04b208549848825104e430c47b8c74809f006c0c48e9700062e4c61280270c9a2ecc0bb959702de00bc8a683ed11f2062c01288b7242d012e9498ac0807f2fec6388a84806f004439a402d859617848e8401b800600b2008c72f0013012c027800f02be000c01b87310036056c025808f219a3eb420d826f230e00fc38e802f029a26fc00481ad00de142c1378201002209f418b92451446016c19c805100aa493c0a180f91c1211447c3405ba48a288c7428055249e494ca3780eb0fce034c70493131dfd01567898eb326b238a2008c36b018a0bcc28b80108013000c0478fad04021ca438e800f0e6206c431e869f06c2145c00490b4809f06bc000404b80061cc400d815b04de00fc10087290e3a00dc0af800f005e505406e84cd04fe461c7c6863d06c20024839908320ae3da47c58ef9050e033c0f5401b807e000c10087290e3a057c0078731087e0c2c00d850900ce1564082836306ce0994135908320ae3da40048643009500de001815f001e1cc401f8037087e0c2c00d850900ce1564082836306ce0994135908320ae3da405080710097013c74a84291d0a205a01bc03f000600dc0478138807f) (ReplayFast.packedGroup 5 0x299a01ad6eb166900ae0018001000e05dc00a8227005e002c016803506e600f4015803f8a822e7a01ec00b0dc200ec1f68211201d00ee1f6803e806b000c00a8227005e14ec28b8073201a0fb4015c0030926002400080070016040c09d8045257623c48489167163a30046388a8c802b00040038015002e522200ac0030002001c0098707002a00ac0f680d080574a1c9d8960a802b000c3a691a32b4608fa009c0032b5e00ac00a81bb0012002c06f802f0026394c48187a9229a006a015c003002a06ec005839d20ee061c01a851904950056004800b2b5e00bc00a801b229a23c48488029173e11ac55e4029a7b600b200dc1d503a241c40e34015a0ee002a006c7170e421692004c9ff0e9a006c368802d001600242a08211002a5bca004c0030e9a006c0048703014d002601e874d00361b44006802f0dd6002c3a18adf00121b8432783ed0076085401485a5058e010c04484eb103a120c015404380060004005802f0e9a006c36886e10c9e0fb401d8215000e073468b4029805e0fb43a686d1005a000400386cd0e2e1c548fe8311061a3dec0cf81a9032600a42978e7f02aa047402e908913463ca463494e11e2100f600180010e9a006c368802d001a00bc37580070016072c0bf95e12d7a0224b05870300260024370864f07da05dc01d8215007a0c448fe830d1ef600a40cf81a90bfa14bc82a90511e223bac72f9089134613b40268be080770b042db805922d208ba00dc0270006006c006948909261b2c0178001000e00ec0838527255a040c022801320a60026004813a804f000c3a6823e803701d40004017800607b4113849329921f12009c00b005a15041088b151742015c36e84e6801b000c127400b8036017c00992bb11ee21f40068027001600b40179229002d002e0058070804f000c00080070e9a07b437480790386177a00dc00b0026018c001805f0002001401692bb11f61eac0388081215e117c13d400b800656bc021801b00c60004006801300be1b7495d88f710fa00142428027104e0294113825907c6085425184eb00160d3c666806880870004006801300be1b7495d88f710fa006c0028063090a0154013c6eb06c24e7c47584eb2bba4af200dc001001a003eb1b8177012d0036001800d00be00b400986dd257623dc43e801b00ca5b7c1f18227001e2b0a00dc013001a006cad7800300be00b495d88f7104e21f447886dd0e820234013895b09065b7c029804307c6089c02840278006017c016806f00f64c241cf86af22e2085403b8259004e011a00dc00300be004c95d88f1218623e4006801b2b5e01ec167839f06ea06f412783950c5e))) (q (ReplayFast.packedGroup 4 0xbc96588f12122293c54c80cd0502146a004d5af0011001e001800d005e001c005802d0026067409290a5074256bc0df4013805e001c005802d00262e4459483a10071004e0058007005a02fc01781590006002c37b802d165211ec1d080190cca56bc027400dab5e00040038005001600b40048b91257623c4848800d0052453c5988bf124c208dc56c400d8006001c005802d01260e8411b80912e49002631b801d02160e8c04a4007805e56bc0068009000e4b2c47890910016022c0148b8e800f000c0008707000e1d341d9809d03e608fc05d844b00c1003608c800980260e9c000800700260024017800d002a006c0054015801600b42a086f70dba194406b92ab01560b1c1ce88871c661a92006c001000e003400b81d10dba00ec5cf400d800600040098707000e1d34006822701420f5c11f400d8026002c016800d007e04cc36e91db11e2424486183a7006900360e88003001a004c00596e711e242448b3823717410036001800d02ee002c29d852b042206bcb858215013d00360bb800100261d34005802d002a00bc015803d07da009c29d83450a620034108863920165b9c2ad80a2804f0054017803d07da403c8068519004d00f6001802d001605dc00a8227007e004c004838302764aec4789091218600d406b8b1b0596) (q (ReplayFast.packedGroup 3 0x401081ff01cd0006ad78005000e2bcc00040058006000401880068003002c00483a1001a00040028009005a002c10c803702310036000800502b1002600281d48003001400380010a16003c02c81d5041e071c00489051206242c41790a10f5a48bc1ba8279000e12b4005802d030205f437c811e8013000c005914f030205cc1a8801f041500160018001000e002c0028009001e58ccacb802f24c24b2c47890910742453c562820b0b8e062c886802480130014005802d0c6e298c005802d000a0e8463b92931206453c0018637157e08dc5d6400580160004016800d000a002458b400d80060004003800b001e) (ReplayFast.packedGroup 2 0x1800104da000400180050042001c008808f04ba049a003c003000202a4003816904a5001e0008003004601f2002c0010a0e000c0008203010e073c136807d006602a40048117275e01fc002800680130004001807d006602a49d78126800f01047fd40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37970 : (runProg 6 (evenMask 217) (s37970,get4 s37970 0) p37970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s37970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3477,(R Z7736 u30 30),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1787 u39 39),Z5802,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2693,Z6787,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z168 68),Z3713,(R (R Z7850 u46 46) u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1115 86),Z5396,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R Z2885 u64 64),(R Z7043 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5505,Z1326,Z1326⟩,⟨(R u124 Z2276 124),Z6338,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7333 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4469 u39 39) u102 102) u103 103),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1495 u85 85),(R Z5693 u102 102),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2493,(R Z6549 u30 30),Z2493,Z2493⟩,⟨Z3247,(R Z7525 u30 30),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3547,(R Z7760 u30 30),(R u65 Z24 65)⟩,⟨(R Z890 u22 22),Z4692,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1827 4),Z5839,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z6855 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3750,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1164 87),Z5424,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2156,Z6138,Z2156,Z2156⟩,⟨Z2909,(R Z7128 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R Z514 u15 15),(R Z4276 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1358,(R (R Z5540 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2332,(R Z6398 u64 64),Z2332,Z2332⟩,⟨(R u124 Z3090 124),(R (R Z7394 u46 46) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z691 78),(R (R (R Z4513 u39 39) u103 103) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1557 32),(R (R Z5720 u39 39) u103 103),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6594,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,(R Z7622 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7791 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z950 87),(R Z5317 u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1863 68),(R Z5915 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6913 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3794,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1218 87),(R (R Z5457 u39 39) u103 103),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2210,Z6206,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4316,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1387,Z5565,Z1387,Z1387⟩,⟨Z2407,(R Z6453 u30 30),Z2407,Z2407⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7447 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4536 u39 39) u103 103),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1623 32),(R (R Z5741 u39 39) u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,(R Z6652 u64 64),Z2607,Z2607⟩,⟨Z3375,(R Z7659 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3644,(R Z7827 u46 46),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z5362 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2042,Z6006,Z2042,Z2042⟩,⟨(R u53 Z2807 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z5477,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z6274,Z2237,Z2237⟩,⟨(R u57 Z2954 57),(R (R Z7253 u30 30) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z595,(R Z4374 u102 102),Z595,Z595⟩,⟨(R u124 Z1424 124),(R (R (R Z5658 u39 39) u102 102) u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2472,Z6502,Z2472,Z2472⟩,⟨Z3199,(R Z7479 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z750 79),(R Z4587 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1706,(R Z5775 u106 106),Z1706,Z1706⟩,⟨Z2659,(R (R Z6700 u46 46) u64 64),Z2659,Z2659⟩,⟨Z3422,(R Z7691 u30 30),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R Z7742 u30 30),(R u1 Z11 1)⟩,⟨(R u1 Z828 1),Z4660,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1793,Z5810,Z1793,Z1793⟩,⟨Z2698,(R Z6805 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z172 68),Z3725,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1119 86),Z5401,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2100 57),(R Z6086 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,(R Z7067 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,⟨Z1331,(R Z5524 u102 102),Z1331,Z1331⟩,⟨(R Z2290 u106 106),Z6350,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7356 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4480 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1499 u85 85),(R Z5701 u102 102),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2497,(R Z6557 u30 30),Z2497,Z2497⟩,⟨Z3263,(R Z7562 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R (R Z7764 u30 30) u46 46),(R u65 Z28 65)⟩,⟨(R u86 Z901 86),Z4706,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1834 4),Z5846,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R Z6862 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3758,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5430,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨(R Z2161 u46 46),Z6162,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2916 57),(R Z7134 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4284,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1364,(R Z5544 u106 106),Z1364,Z1364⟩,⟨Z2342,(R Z6409 u30 30),Z2342,Z2342⟩,⟨(R u124 Z3094 124),(R Z7407 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4518 u39 39) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u79 Z1591 79),(R (R Z5725 u39 39) u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6610,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,Z7637,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7799 u46 46),Z88⟩,⟨Z967,Z5323,Z967,Z967⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z6940,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3800,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R (R Z5462 u39 39) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,Z6222,Z2219,Z2219⟩,⟨(R u121 Z2936 121),Z7207,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4328 u39 39) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1391,Z5571,Z1391,Z1391⟩,⟨(R u79 Z2431 79),Z6466,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7452 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4546 u39 39) u103 103),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5746 u39 39) u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,Z6666,Z2613,Z2613⟩,⟨Z3382,Z7671,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,(R Z7833 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R Z5369 u39 39) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨(R u117 Z2834 117),(R Z7015 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨Z1296,Z5483,Z1296,Z1296⟩,⟨Z2241,Z6294,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7264 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4385,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1436 124),(R (R Z5666 u102 102) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6518 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3207,(R (R Z7485 u46 46) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z754 79),Z4600,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1720,(R Z5785 u106 106),Z1720,Z1720⟩,⟨Z2665,(R Z6712 u64 64),Z2665,Z2665⟩,⟨Z3428,(R Z7701 u46 46),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R (R Z7747 u30 30) u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u103 103),Z5822,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2706 124),(R Z6828 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 (R Z1124 u85 85) 86),Z5410,(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨(R u121 Z2125 121),Z6110,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,(R Z7078 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R Z462 u14 14),(R Z3935 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1338,(R Z5531 u102 102),Z1338,Z1338⟩,⟨(R Z2318 u46 46),(R Z6362 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3040 121),(R Z7373 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4494 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R (R Z5709 u39 39) u103 103) u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2502,(R (R Z6565 u30 30) u64 64),Z2502,Z2502⟩,⟨Z3298,Z7576,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R (R Z7768 u30 30) u64 64),(R u65 Z32 65)⟩,⟨Z917,Z4717,Z917,Z917⟩,⟨(R u68 Z1848 68),Z5856,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R Z6874 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3775,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1182,(R Z5446 u102 102),Z1182,Z1182⟩,⟨Z2195,Z6174,Z2195,Z2195⟩,⟨(R u57 Z2921 57),(R Z7148 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4292,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1370,Z5551,Z1370,Z1370⟩,⟨Z2347,Z6422,Z2347,Z2347⟩,⟨(R u124 Z3098 124),(R Z7430 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4525 u39 39) u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u79 Z1595 79),(R (R Z5730 u39 39) u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2576,(R Z6626 u64 64),Z2576,Z2576⟩,⟨Z3351,(R Z7642 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3629,(R Z7808 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z5333,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z6970 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3826,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1250 57),(R Z5467 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,Z6234,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z7228 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4350,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),Z5580,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u79 Z2440 79),Z6486,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3158,(R Z7467 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4552 u39 39) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1674 1),(R Z5755 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z6678,Z2623,Z2623⟩,⟨Z3388,(R Z7681 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3689,(R Z7838 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z5376 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2073,Z6034,Z2073,Z2073⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7028,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1313 u30 30),Z5488,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2249,(R Z6309 u30 30),Z2249,Z2249⟩,⟨(R u121 Z2981 121),(R Z7282 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4406,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1461,(R Z5679 u102 102),Z1461,Z1461⟩,⟨Z2484,(R Z6533 u30 30),Z2484,Z2484⟩,⟨(R Z3232 u64 64),Z7506,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1735,Z5791,Z1735,Z1735⟩,⟨Z2670,Z6733,Z2670,Z2670⟩,⟨Z3445,Z7720,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z7755 u30 30) u46 46),(R u65 Z20 65)⟩,⟨Z879,Z4678,Z879,Z879⟩,⟨(R Z1817 u103 103),Z5830,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2715,(R Z6842 u30 30),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z192 1),Z3737,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1160 87),(R (R Z5420 u39 39) u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2138,Z6126,Z2138,Z2138⟩,⟨Z2905,Z7112,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z472 78),Z4256,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1344,(R (R Z5535 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2323,Z6378,Z2323,Z2323⟩,⟨(R u124 Z3085 124),Z7386,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4509 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1545 78),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2506,Z6570,Z2506,Z2506⟩,⟨(R Z3314 u96 96),(R (R Z7593 u30 30) u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,(R Z7783 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,Z4730,Z941,Z941⟩,⟨(R u68 Z1857 68),Z5865,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R Z6897 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3782,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 (R u86 Z1209 86) 87),(R Z5453 u102 102),(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2206,Z6190,Z2206,Z2206⟩,⟨(R u57 Z2928 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,Z4306,Z546,Z546⟩,⟨Z1375,Z5558,Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6442,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u124 Z3102 124),(R Z7440 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4530 u39 39) u103 103),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R (R Z5734 u39 39) u103 103),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2598,(R Z6638 u46 46),Z2598,Z2598⟩,⟨Z3357,(R (R Z7648 u30 30) u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R Z7817 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5352 u39 39) u102 102) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),(R Z5990 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6991 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z5473,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,(R Z6254 u30 30),Z2233,Z2233⟩,⟨Z2946,(R Z7244 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),Z4365,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1405 32),(R (R (R Z5654 u39 39) u102 102) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2454,(R Z6492 u64 64),Z2454,Z2454⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7473 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4576 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1694 65),(R Z5767 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z6690 u46 46),Z2645,Z2645⟩,⟨Z3415,(R Z7686 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,(R Z7843 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),Z5389,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6054,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R Z2880 u64 64),(R Z7035 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,Z5494,Z1319,Z1319⟩,⟨(R Z2266 u60 60),Z6322,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3012 57),(R (R Z7289 u46 46) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4417,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u30 30),(R Z5687 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2488,(R Z6541 u30 30),Z2488,Z2488⟩,⟨Z3237,Z7514,Z3237,Z3237⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4643,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1762 u106 106),Z5796,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,(R Z6754 u30 30),Z2679,Z2679⟩,⟨Z3470,Z7730,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3483,(R (R Z7737 u30 30) u46 46),(R u1 Z7 1)⟩,⟨(R u78 Z797 78),Z4651,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1788 u39 39),Z5805,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2694 124),(R Z6789 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3715,(R (R Z7851 u46 46) u64 64),(R u68 Z169 68)⟩,⟨(R u86 Z1116 86),Z5397,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2890,Z7048,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5508,Z1328,Z1328⟩,⟨(R u124 Z2278 124),Z6342,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7337,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),(R (R (R Z4470 u39 39) u102 102) u103 103),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,(R Z5694 u102 102),Z1496,Z1496⟩,⟨Z2494,(R Z6550 u30 30),Z2494,Z2494⟩,⟨Z3258,(R (R Z7527 u30 30) u46 46),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R Z7761 u30 30),(R u65 Z25 65)⟩,⟨(R u86 Z895 86),Z4694,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1828 4),Z5841,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6857,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z225 u85 85),Z3753,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u87 Z1165 87),Z5425,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2157 u46 46),Z6146,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2910,(R Z7131 u30 30),Z2910,Z2910⟩⟩,⟨⟨(R Z515 u15 15),Z4277,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1361,(R (R Z5541 u39 39) u103 103),Z1361,Z1361⟩,⟨Z2334,(R Z6400 u64 64),Z2334,Z2334⟩,⟨(R u124 Z3091 124),(R Z7396 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4514 u39 39) u103 103) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1560 32),(R (R Z5721 u39 39) u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3323,(R Z7627 u46 46),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R (R Z7793 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z954 87),Z5320,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1864 68),Z5935,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R Z2752 u85 85) 117),(R Z6916 u64 64),(R u117 (R Z2752 u85 85) 117),(R u117 (R Z2752 u85 85) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3795,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u86 Z1221 86),(R (R Z5458 u39 39) u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7197,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4324 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1388,Z5566,Z1388,Z1388⟩,⟨Z2413,(R Z6454 u30 30),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7448 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4538 u39 39) u103 103),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5742 u39 39) u103 103),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2608,Z6654,Z2608,Z2608⟩,⟨Z3376,(R Z7663 u46 46),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R Z7828 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R Z5365 u39 39) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨(R u53 Z2808 53),Z7003,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3839,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z5480,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R Z6278 u46 46),Z2238,Z2238⟩,⟨(R u57 Z2955 57),(R Z7254 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,(R (R Z4378 u39 39) u103 103),Z599,Z599⟩,⟨(R u124 Z1429 124),(R (R (R Z5659 u39 39) u102 102) u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6506,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3200,(R Z7482 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R Z4588 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z5778 u106 106),Z1712,Z1712⟩,⟨Z2660,(R Z6706 u64 64),Z2660,Z2660⟩,⟨Z3424,(R (R Z7693 u30 30) u46 46),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z7743 u30 30),(R u1 Z12 1)⟩,⟨Z833,Z4668,Z833,Z833⟩,⟨Z1794,Z5813,Z1794,Z1794⟩,⟨(R u124 Z2700 124),Z6821,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1120 86),Z5402,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u57 Z2102 57),Z6094,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,Z7071,Z2897,Z2897⟩⟩,⟨⟨Z450,Z3886,Z450,Z450⟩,⟨Z1335,(R Z5525 u102 102),Z1335,Z1335⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R (R Z7358 u30 30) u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4484 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u86 Z1531 86),(R Z5704 u102 102),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2498,(R Z6558 u30 30),Z2498,Z2498⟩,⟨(R u124 Z3291 124),(R (R Z7563 u46 46) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z29 65)⟩,⟨(R u86 Z903 86),Z4708,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1836 4),Z5848,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R Z6868 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3759,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u87 (R Z1178 u85 85) 87),(R (R (R Z5443 u39 39) u102 102) u103 103),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨(R Z2162 u46 46),(R Z6166 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2917 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4288,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1367,(R Z5545 u106 106),Z1367,Z1367⟩,⟨Z2344,(R Z6410 u30 30),Z2344,Z2344⟩,⟨(R u124 Z3095 124),Z7416,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4520 u39 39) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1592,(R (R Z5726 u39 39) u103 103),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7639 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3619,Z7801,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z5325,Z970,Z970⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z6942 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3801,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z5463 u39 39) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z6226,Z2220,Z2220⟩,⟨(R u121 Z2937 121),(R Z7211 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4340,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1392,Z5573,Z1392,Z1392⟩,⟨Z2433,Z6470,Z2433,Z2433⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7457 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4548 u39 39) u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5748 u39 39) u103 103),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2618,(R Z6670 u64 64),Z2618,Z2618⟩,⟨Z3384,(R Z7672 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3671,Z7834,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R Z5371 u39 39) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2050,(R Z6026 u64 64),Z2050,Z2050⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7021 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,Z5484,Z1302,Z1302⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7268 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4389,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R (R Z5670 u102 102) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2481,Z6526,Z2481,Z2481⟩,⟨Z3208,(R Z7487 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z755 79),Z4616,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1723,(R Z5788 u106 106),Z1723,Z1723⟩,⟨Z2666,Z6716,Z2666,Z2666⟩,⟨Z3430,Z7703,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R (R Z7750 u30 30) u46 46),(R u1 Z16 1)⟩,⟨(R Z859 u85 85),Z4672,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1814 u103 103),Z5823,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2707 124),Z6831,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 (R Z1125 u85 85) 86),Z5411,(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2902,(R Z7081 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z464,Z3942,Z464,Z464⟩,⟨Z1339,(R (R (R Z5532 u39 39) u103 103) u106 106),Z1339,Z1339⟩,⟨(R Z2319 u46 46),Z6366,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3041 121),(R Z7376 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4498 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z5710 u39 39) u103 103) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2503,(R (R Z6566 u30 30) u64 64),Z2503,Z2503⟩,⟨(R u124 Z3301 124),(R Z7577 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3582,(R Z7772 u46 46),(R u65 Z33 65)⟩,⟨Z926,Z4718,Z926,Z926⟩,⟨(R u68 Z1851 68),Z5858,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z6877 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,Z3776,Z281,Z281⟩,⟨(R u32 Z1200 32),(R Z5447 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨(R u57 Z2922 57),(R Z7151 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z535,Z4294,Z535,Z535⟩,⟨Z1372,Z5552,Z1372,Z1372⟩,⟨(R u78 Z2378 78),Z6426,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3099 124),(R Z7433 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4526 u39 39) u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R (R Z5731 u39 39) u103 103),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2581,(R Z6628 u64 64),Z2581,Z2581⟩,⟨Z3352,(R Z7643 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R Z7812 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z5334,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z5982,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2780 117),Z6976,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3827,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R Z5468 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R Z7234 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4352,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,Z5583,Z1396,Z1396⟩,⟨(R u79 Z2443 79),(R Z6489 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7468,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4556 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1680,(R Z5759 u106 106),Z1680,Z1680⟩,⟨Z2634,Z6682,Z2634,Z2634⟩,⟨Z3390,(R Z7682 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3690,(R (R Z7839 u46 46) u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z5380 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨Z2859,(R Z7030 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z404 1),Z3874,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1315,Z5490,Z1315,Z1315⟩,⟨Z2253,(R Z6310 u30 30),Z2253,Z2253⟩,⟨Z2999,Z7284,Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4408,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1464,(R Z5680 u102 102),Z1464,Z1464⟩,⟨Z2485,(R Z6534 u30 30),Z2485,Z2485⟩,⟨(R Z3233 u64 64),(R Z7508 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4634,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1736,Z5792,Z1736,Z1736⟩,⟨Z2672,Z6740,Z2672,Z2672⟩,⟨Z3446,(R Z7722 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7756 u30 30),(R u65 Z21 65)⟩,⟨(R Z885 u22 22),Z4686,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1818,Z5831,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z6845 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1161 87),(R Z5421 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2145,(R Z6129 u30 30),Z2145,Z2145⟩,⟨Z2906,(R Z7117 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z478 78),(R Z4268 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1346,(R (R Z5536 u39 39) u103 103),Z1346,Z1346⟩,⟨Z2325,Z6382,Z2325,Z2325⟩,⟨(R u124 Z3086 124),(R Z7387 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4510 u102 102),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5717 u39 39) u103 103),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2507,Z6574,Z2507,Z2507⟩,⟨Z3317,(R Z7595 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,(R Z7786 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u23 23),Z4731,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1859 68),Z5868,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z6900 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3787,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R (R (R Z5454 u39 39) u103 103) u106 106),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2207,(R Z6193 u30 30),Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z7172 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1377,Z5559,Z1377,Z1377⟩,⟨Z2401,(R Z6446 u64 64),Z2401,Z2401⟩,⟨(R u124 Z3103 124),(R Z7443 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4532 u39 39) u103 103),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1611 32),(R (R Z5736 u39 39) u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,Z6642,Z2601,Z2601⟩,⟨Z3359,(R Z7649 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,Z7821,(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R Z5355 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5994,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6993 u30 30),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3831,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),Z5474,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z6258,Z2234,Z2234⟩,⟨(R u57 Z2951 57),(R Z7248 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4366,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1406 32),(R (R (R Z5655 u39 39) u102 102) u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2459,(R Z6493 u30 30),Z2459,Z2459⟩,⟨(R (R Z3183 u30 30) u46 46),Z7474,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4584 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1698 65),(R Z5772 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6694 u46 46),Z2648,Z2648⟩,⟨Z3417,(R Z7687 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3707,(R Z7844 u46 46),(R u68 Z165 68)⟩,⟨(R (R Z1044 u22 22) u23 23),Z5390,(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6058,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2881 u64 64),(R Z7036 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,Z5498,Z1320,Z1320⟩,⟨(R Z2267 u60 60),Z6326,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3013 57),(R Z7292 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1472 u30 30),(R Z5689 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2490,(R Z6542 u30 30),Z2490,Z2490⟩,⟨Z3243,(R Z7518 u46 46),Z3243,Z3243⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4644,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5797,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2690 u60 60),(R Z6760 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3471,(R Z7731 u64 64),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7738 u30 30),(R u1 Z8 1)⟩,⟨(R u78 Z799 78),Z4652,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,Z5806,Z1789,Z1789⟩,⟨Z2696,(R Z6792 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z170 68),Z3718,(R Z7852 u64 64),(R u68 Z170 68)⟩,⟨(R u86 Z1117 86),Z5398,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2089 57),Z6078,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2893,(R Z7052 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z431 65),Z3883,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1329,(R (R (R Z5521 u39 39) u102 102) u103 103),Z1329,Z1329⟩,⟨(R u124 Z2285 124),(R Z6346 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7342 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R Z4472 u39 39) u102 102) u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1497 u85 85),(R Z5696 u102 102),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2495,(R (R Z6553 u30 30) u46 46),Z2495,Z2495⟩,⟨Z3259,(R (R Z7530 u30 30) u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,(R (R Z7762 u30 30) u64 64),(R u65 Z26 65)⟩,⟨(R u86 Z897 86),Z4702,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1831 4),Z5842,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2727 53),(R Z6859 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z228,Z3754,Z228,Z228⟩,⟨(R u87 Z1172 87),Z5427,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2158 u46 46),Z6150,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2911,(R Z7132 u30 30),Z2911,Z2911⟩⟩,⟨⟨Z517,Z4280,Z517,Z517⟩,⟨Z1362,(R Z5542 u106 106),Z1362,Z1362⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨(R u124 Z3092 124),(R Z7397 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4516 u39 39) u103 103) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1566,(R (R Z5723 u39 39) u103 103),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6602,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3325,(R (R Z7629 u46 46) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,(R Z7795 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z956 87),Z5321,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1865,Z5954,Z1865,Z1865⟩,⟨Z2753,(R Z6931 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),Z3797,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u86 Z1224 86),(R (R Z5459 u39 39) u103 103),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2216,Z6214,Z2216,Z2216⟩,⟨(R u121 Z2934 121),(R Z7198 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4326 u39 39) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1389,Z5568,Z1389,Z1389⟩,⟨(R (R Z2426 u15 15) u39 39),Z6458,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7449 u30 30) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4540 u39 39) u103 103),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5743 u39 39) u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2610,(R Z6658 u46 46),Z2610,Z2610⟩,⟨Z3378,(R Z7666 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R (R Z7829 u46 46) u64 64),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z5366 u39 39) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2045,(R Z6014 u46 46),Z2045,Z2045⟩,⟨(R u53 Z2817 53),(R Z7005 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3840,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1282,Z5481,Z1282,Z1282⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R u57 Z2956 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,(R (R Z4380 u39 39) u103 103),Z618,Z618⟩,⟨(R u124 Z1430 124),(R (R (R Z5661 u39 39) u102 102) u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6510,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3205,(R Z7483 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z752 79),Z4589,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1717,(R Z5781 u106 106),Z1717,Z1717⟩,⟨Z2661,(R Z6708 u64 64),Z2661,Z2661⟩,⟨Z3425,(R Z7695 u30 30),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R (R Z7744 u30 30) u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4669,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z5817,Z1799,Z1799⟩,⟨(R u124 Z2701 124),Z6823,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1121 86),Z5403,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2121 121),(R Z6098 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2899,Z7076,Z2899,Z2899⟩⟩,⟨⟨Z456,Z3910,Z456,Z456⟩,⟨Z1336,(R Z5526 u102 102),Z1336,Z1336⟩,⟨Z2308,Z6358,Z2308,Z2308⟩,⟨(R u121 Z3038 121),(R (R Z7361 u30 30) u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4488 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1532 78),(R Z5707 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,(R Z6561 u30 30),Z2499,Z2499⟩,⟨(R u124 Z3295 124),Z7567,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R Z7766 u30 30),(R u65 Z30 65)⟩,⟨(R u86 Z908 86),Z4714,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1837 4),Z5849,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z6870 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u86 Z257 86),Z3762,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u87 (R Z1179 u85 85) 87),(R (R Z5444 u102 102) u106 106),(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2189,(R Z6168 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R Z7141 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z529,Z4290,Z529,Z529⟩,⟨Z1368,(R Z5549 u106 106),Z1368,Z1368⟩,⟨Z2345,Z6414,Z2345,Z2345⟩,⟨(R u124 Z3096 124),(R Z7424 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4522 u39 39) u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R Z5727 u39 39) u103 103),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2560,Z6618,Z2560,Z2560⟩,⟨Z3339,Z7640,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R Z7804 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z5326,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z5970,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R Z6945 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1244 57),(R Z5464 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2221,(R Z6230 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7220,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4344,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1393,Z5575,Z1393,Z1393⟩,⟨(R u79 Z2434 79),Z6474,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7460 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4550 u39 39) u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1659,(R (R Z5749 u39 39) u103 103),Z1659,Z1659⟩,⟨Z2620,(R Z6672 u64 64),Z2620,Z2620⟩,⟨Z3385,(R Z7674 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,(R Z7836 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R Z5372 u39 39) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u39 39),(R Z6028 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2843 117),(R Z7023 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1310 u30 30),Z5486,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2243,Z6302,Z2243,Z2243⟩,⟨(R u121 Z2977 121),(R Z7274 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4392,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1447,(R (R Z5671 u102 102) u106 106),Z1447,Z1447⟩,⟨Z2482,(R Z6530 u64 64),Z2482,Z2482⟩,⟨Z3209,(R Z7488 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z756 79),Z4620,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1729,Z5789,Z1729,Z1729⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,⟨Z3441,(R Z7704 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R (R Z7753 u30 30) u64 64),(R u1 Z17 1)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨Z1815,Z5826,Z1815,Z1815⟩,⟨(R u124 Z2709 124),(R Z6838 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3733,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 (R Z1126 u85 85) 86),Z5414,(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨(R u121 Z2128 121),Z6118,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2903,Z7087,Z2903,Z2903⟩⟩,⟨⟨(R Z466 u14 14),Z3971,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1340,(R (R Z5533 u39 39) u103 103),Z1340,Z1340⟩,⟨(R Z2320 u46 46),Z6370,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3083 124),Z7377,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4506 u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R (R Z5713 u39 39) u103 103) u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2504,(R (R Z6567 u30 30) u64 64),Z2504,Z2504⟩,⟨(R u124 Z3302 124),Z7586,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7778 u46 46),(R u65 Z34 65)⟩,⟨(R Z938 u23 23),Z4719,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1853 68),Z5859,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3778,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u32 Z1202 32),(R Z5449 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨(R u57 Z2926 57),(R Z7159 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4298,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1373,Z5553,Z1373,Z1373⟩,⟨(R u78 Z2384 78),Z6430,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3100 124),(R Z7434 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4527 u39 39) u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u87 Z1597 87),(R (R Z5732 u39 39) u103 103),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2582,Z6630,Z2582,Z2582⟩,⟨Z3353,(R Z7646 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R Z7813 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z5338,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z5986,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2781 117),(R Z6978 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3828,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5469 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z6250,Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R Z7237 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4354,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1399 32),Z5586,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u79 Z2446 79),(R Z6490 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7469,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4564 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1689 65),(R Z5760 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6686 u64 64),Z2635,Z2635⟩,⟨Z3412,(R Z7683 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,(R Z7841 u64 64),(R u68 Z162 68)⟩,⟨Z1018,(R Z5381 u106 106),Z1018,Z1018⟩,⟨(R (R Z2077 u102 102) u103 103),Z6046,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2865,(R Z7031 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z405 1),Z3875,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1316,Z5492,Z1316,Z1316⟩,⟨Z2255,Z6314,Z2255,Z2255⟩,⟨(R u57 Z3010 57),(R Z7287 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4414,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1469 u30 30),(R Z5681 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2486,(R Z6537 u30 30),Z2486,Z2486⟩,⟨(R Z3234 u64 64),Z7510,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4636,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5794,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2673,Z6742,Z2673,Z2673⟩,⟨Z3447,(R Z7728 u46 46),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R (R Z7758 u30 30) u64 64),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),Z4690,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1822 4),Z5834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1162 87),Z5422,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2150,(R Z6130 u30 30),Z2150,Z2150⟩,⟨Z2907,(R Z7124 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4272 u39 39) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1347,(R (R Z5537 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2326,(R Z6386 u46 46),Z2326,Z2326⟩,⟨(R u124 Z3088 124),Z7389,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4511 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R (R Z5718 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6578,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3318,(R (R Z7596 u30 30) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R Z7787 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u23 23),Z4732,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1860 68),Z5871,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z6902,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3789,Z334,Z334⟩,⟨(R u87 (R u86 Z1212 86) 87),(R (R Z5455 u39 39) u103 103),(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2208,(R Z6194 u30 30),Z2208,Z2208⟩,⟨(R u121 Z2930 121),(R Z7178 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4311,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1381,Z5560,Z1381,Z1381⟩,⟨Z2402,(R Z6448 u64 64),Z2402,Z2402⟩,⟨(R u124 Z3104 124),(R Z7444 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4533 u39 39) u103 103),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1612 32),(R (R Z5737 u39 39) u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,Z6646,Z2602,Z2602⟩,⟨Z3372,(R (R Z7651 u30 30) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3641,(R Z7822 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z5356 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1950 u46 46),Z5998,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6995 u30 30),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),Z5475,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨(R u57 Z2952 57),(R Z7251 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4367,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u60 60),(R (R (R Z5656 u39 39) u102 102) u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2461,(R Z6494 u30 30),Z2461,Z2461⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7475 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4585 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1700 65),(R Z5773 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6697 u46 46) u64 64),Z2649,Z2649⟩,⟨Z3418,(R Z7688 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3710,(R (R Z7845 u46 46) u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1113 86),Z5391,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2081 u103 103),(R Z6061 u30 30),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2883 u64 64),Z7038,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨(R Z2268 u60 60),Z6330,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3014 57),(R Z7306 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4419,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,(R Z5691 u102 102),Z1473,Z1473⟩,⟨Z2491,(R Z6545 u30 30),Z2491,Z2491⟩,⟨Z3245,Z7520,Z3245,Z3245⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4645,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5800,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2691 u60 60),(R Z6763 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3472,(R Z7733 u30 30),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7740 u30 30) u64 64),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u39 39),Z5809,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2697 124),Z6798,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3719,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1118 86),Z5399,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2894,(R Z7058 u30 30),Z2894,Z2894⟩⟩,⟨⟨Z436,Z3884,Z436,Z436⟩,⟨Z1330,(R (R Z5522 u102 102) u106 106),Z1330,Z1330⟩,⟨(R u124 Z2287 124),(R Z6348 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7353 u30 30),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4476 u102 102) u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1498 u85 85),(R Z5697 u102 102),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2496,(R (R Z6554 u30 30) u46 46),Z2496,Z2496⟩,⟨Z3260,(R Z7556 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R (R Z7763 u30 30) u46 46),(R u65 Z27 65)⟩,⟨Z899,Z4704,Z899,Z899⟩,⟨(R u4 Z1833 4),Z5845,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z6861,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3756,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5429,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨(R Z2159 u46 46),(R Z6154 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2914 57),(R (R Z7133 u30 30) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4281,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1363,(R Z5543 u106 106),Z1363,Z1363⟩,⟨Z2339,Z6406,Z2339,Z2339⟩,⟨(R u124 Z3093 124),Z7399,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4517 u39 39) u103 103),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 Z1590 87),(R (R Z5724 u39 39) u103 103),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6606,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3327,(R Z7633 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,Z7797,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z961 87),Z5322,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z6934,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3799,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R (R Z5460 u39 39) u103 103),Z1235,Z1235⟩,⟨Z2217,(R Z6218 u46 46),Z2217,Z2217⟩,⟨(R u121 Z2935 121),(R Z7201 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4327 u39 39) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1390,Z5570,Z1390,Z1390⟩,⟨Z2428,Z6462,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7450 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4545 u39 39) u103 103),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5745 u39 39) u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2611,Z6662,Z2611,Z2611⟩,⟨Z3380,(R Z7669 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,(R Z7832 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z5367 u39 39) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2046,Z6018,Z2046,Z2046⟩,⟨(R u117 Z2833 117),(R Z7008 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z384,Z3841,Z384,Z384⟩,⟨Z1288,Z5482,Z1288,Z1288⟩,⟨Z2240,(R Z6290 u64 64),Z2240,Z2240⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7261 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z619,(R Z4384 u106 106),Z619,Z619⟩,⟨(R u124 Z1435 124),(R (R (R Z5662 u39 39) u102 102) u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6514,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3206,(R Z7484 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z753 79),Z4593,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1718,(R Z5782 u106 106),Z1718,Z1718⟩,⟨Z2663,(R Z6710 u64 64),Z2663,Z2663⟩,⟨Z3427,(R (R Z7696 u30 30) u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R Z7745 u30 30),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4670,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5821,Z1805,Z1805⟩,⟨(R u124 Z2703 124),(R Z6825 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z175,Z3729,Z175,Z175⟩,⟨(R u86 (R Z1123 u85 85) 86),Z5407,(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨(R u121 Z2123 121),(R Z6100 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2900,Z7077,Z2900,Z2900⟩⟩,⟨⟨(R Z461 u14 14),Z3914,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,(R Z5528 u102 102),Z1337,Z1337⟩,⟨(R Z2316 u46 46),(R Z6361 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7366 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4490 u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1533,(R (R (R Z5708 u39 39) u103 103) u106 106),Z1533,Z1533⟩,⟨Z2500,(R Z6562 u30 30),Z2500,Z2500⟩,⟨(R u124 Z3296 124),(R Z7574 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7767 u30 30) u64 64),(R u65 Z31 65)⟩,⟨Z914,Z4716,Z914,Z914⟩,⟨(R u4 Z1838 4),Z5852,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z6873 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3763,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R Z5445 u102 102),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2194,Z6170,Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R Z7144 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4291,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1369,(R Z5550 u106 106),Z1369,Z1369⟩,⟨Z2346,Z6418,Z2346,Z2346⟩,⟨(R u124 Z3097 124),Z7428,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4524 u39 39) u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1594 87),(R (R Z5728 u39 39) u103 103),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2573,Z6622,Z2573,Z2573⟩,⟨Z3341,Z7641,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3621,Z7806,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5329 u39 39) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5974,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2759 53),(R Z6958 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z5465 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z6232 u64 64),Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R Z7226 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4346,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5576,Z1394,Z1394⟩,⟨(R u79 Z2437 79),(R Z6478 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7464 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4551 u39 39) u103 103),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u1 Z1663 1),(R (R Z5752 u39 39) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,(R Z6674 u46 46),Z2621,Z2621⟩,⟨Z3386,(R Z7677 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R Z7837 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z5375 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u39 39),Z6030,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7026 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3868,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1311 u30 30),Z5487,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2247,Z6306,Z2247,Z2247⟩,⟨(R u121 Z2979 121),(R Z7279 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4404,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1458,(R Z5675 u102 102),Z1458,Z1458⟩,⟨Z2483,(R Z6532 u64 64),Z2483,Z2483⟩,⟨Z3211,Z7501,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z757 79),Z4628,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1734,Z5790,Z1734,Z1734⟩,⟨Z2669,(R Z6730 u64 64),Z2669,Z2669⟩,⟨Z3443,(R Z7719 u46 46),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R Z7754 u30 30),(R u1 Z18 1)⟩,⟨Z873,Z4676,Z873,Z873⟩,⟨(R Z1816 u103 103),Z5827,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u124 Z2710 124),(R Z6839 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3735,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 (R Z1127 u85 85) 86),Z5417,(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨(R Z2131 u106 106),Z6122,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2904,Z7107,Z2904,Z2904⟩⟩,⟨⟨Z469,Z4254,Z469,Z469⟩,⟨Z1341,(R (R Z5534 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2322,Z6374,Z2322,Z2322⟩,⟨(R u124 Z3084 124),(R Z7384 u46 46),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4508 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 Z1544 86),(R (R (R Z5715 u39 39) u103 103) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2505,(R (R Z6568 u30 30) u64 64),Z2505,Z2505⟩,⟨(R u124 Z3307 124),(R Z7591 u30 30),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z35,Z3587,(R Z7781 u64 64),Z35⟩,⟨(R Z940 u23 23),Z4720,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1854 68),Z5862,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R Z6883 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z3780,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z5450 u102 102),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2202,Z6186,Z2202,Z2202⟩,⟨(R u57 Z2927 57),(R Z7162 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,Z4300,Z543,Z543⟩,⟨Z1374,Z5557,Z1374,Z1374⟩,⟨(R u78 Z2390 78),(R Z6434 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3101 124),Z7439,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4528 u39 39) u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u79 Z1598 79),(R (R Z5733 u39 39) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2585,Z6634,Z2585,Z2585⟩,⟨Z3355,(R Z7647 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R (R Z7814 u46 46) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z5339,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,(R Z5989 u30 30),Z1947,Z1947⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6981 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3829,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5472 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z6253 u30 30),Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z7243,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4362,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1400 32),(R (R (R (R Z5653 u39 39) u102 102) u103 103) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2448 u103 103),(R Z6491 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7470 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4567 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1692 65),(R Z5766 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z6688 u64 64),Z2639,Z2639⟩,⟨Z3413,(R (R Z7684 u46 46) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3692,(R Z7842 u64 64),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),Z5388,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6050,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2878,(R (R Z7033 u46 46) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5493,Z1317,Z1317⟩,⟨Z2264,Z6318,Z2264,Z2264⟩,⟨(R u57 Z3011 57),(R Z7288 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4416,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1470 u30 30),(R Z5686 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2487,(R Z6538 u30 30),Z2487,Z2487⟩,⟨(R Z3235 u64 64),(R Z7511 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4641,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1761 u102 102),Z5795,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2678,(R Z6747 u64 64),Z2678,Z2678⟩,⟨Z3469,(R (R Z7729 u46 46) u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R (R Z7759 u30 30) u46 46),(R u65 Z23 65)⟩,⟨Z888,Z4691,Z888,Z888⟩,⟨(R u4 Z1825 4),Z5837,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R Z6852 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3741,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1163 87),Z5423,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨Z2908,(R Z7127 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4275 u106 106),Z493,Z493⟩,⟨Z1349,(R (R Z5538 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2328,Z6394,Z2328,Z2328⟩,⟨(R u124 Z3089 124),(R Z7392 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4512 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1554 32),(R (R Z5719 u39 39) u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6582,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,(R Z7617 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,(R Z7790 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z948 87),(R Z5315 u102 102),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1862 68),(R Z5914 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z6910,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3793,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1215 87),(R (R Z5456 u39 39) u103 103),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2209,Z6202,Z2209,Z2209⟩,⟨(R u121 Z2931 121),(R Z7187 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4314,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,Z5564,Z1384,Z1384⟩,⟨Z2404,Z6450,Z2404,Z2404⟩,⟨Z3105,(R Z7445 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4534 u39 39) u103 103),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1614 32),(R (R Z5738 u39 39) u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2606,(R Z6650 u64 64),Z2606,Z2606⟩,⟨Z3373,(R Z7656 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,(R Z7823 u46 46),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z5361 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨Z2806,(R (R Z6997 u30 30) u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R u57 Z2953 57),(R Z7252 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4368,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1423,(R (R (R Z5657 u39 39) u102 102) u103 103),Z1423,Z1423⟩,⟨Z2463,Z6498,Z2463,Z2463⟩,⟨Z3197,(R Z7478 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),(R Z4586 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1703 65),(R Z5774 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R (R Z6698 u46 46) u64 64),Z2658,Z2658⟩,⟨Z3420,(R Z7689 u30 30),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3712,(R Z7847 u64 64),(R u68 Z167 68)⟩,⟨(R u86 Z1114 86),Z5395,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2082 u102 102),(R Z6062 u30 30),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2884 u64 64),Z7042,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,Z5502,Z1325,Z1325⟩,⟨(R u124 Z2274 124),(R Z6334 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3015 57),(R Z7319 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1476,(R Z5692 u102 102),Z1476,Z1476⟩,⟨Z2492,(R Z6546 u30 30),Z2492,Z2492⟩,⟨Z3246,(R Z7523 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z791 79),Z4646,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,Z5801,Z1765,Z1765⟩,⟨(R Z2692 u60 60),Z6781,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3475,(R Z7735 u30 30),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37970 ok37970)
