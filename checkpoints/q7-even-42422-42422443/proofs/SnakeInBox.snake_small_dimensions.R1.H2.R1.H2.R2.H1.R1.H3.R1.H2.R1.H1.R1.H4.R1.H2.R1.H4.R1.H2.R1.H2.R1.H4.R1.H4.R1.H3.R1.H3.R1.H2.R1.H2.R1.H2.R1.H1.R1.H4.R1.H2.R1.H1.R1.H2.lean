import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26810 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1008918475777507404) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 139646433083446) (lf 1417261) (lf 1417261)) (node (lf 6241853523) (lf 1022408384810631188) (lf 6241853523) (lf 6241853523)) (node (lf 8523800679) (lf 8560262115688654241824) (lf 8523800679) (lf 8523800679))) (node (node (lf 13624254603) (lf 1080989263820882020) (lf 13624254603) (lf 13624254603)) (node (lf 828761849185206420) (lf 8486511182484352008250) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510272591) (lf 101163324899384) (lf 6510272591) (lf 6510272591)) (node (lf 3326221) (lf 8560262136579375169606) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 8412634126500250615852) (lf 5838921751) (lf 5838921751)) (node (lf 4228325409) (lf 1008926169741606990) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 693632414114856974) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 15100813465) (lf 8855355988668131672116) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 1026943868396666976) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 7969714098252183502870) (lf 15906676941) (lf 15906676941)) (lf 918828890909671468))) (node (node (node (lf 1204363) (lf 123154362794062) (lf 1204363) (lf 1204363)) (node (lf 11879669927) (lf 1135030259721961526) (lf 11879669927) (lf 11879669927)) (node (lf 5973401623) (lf 1044959918186889238) (lf 5973401623) (lf 5973401623)) (node (lf 1040507) (lf 828759094633889840) (lf 1040507) (lf 1040507))) (node (node (lf 7527046280383705464964) (lf 1135039056419192944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 12913288357932333449294) (lf 1022435875957178438) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3162407)) (node (node (lf 10268893333) (lf 9298122878036193493036) (lf 10268893333) (lf 10268893333)) (node (lf 6778593349) (lf 1135033558256894030) (lf 6778593349) (lf 6778593349)) (node (lf 108807456308923179341512744) (lf 7231952417295469838350) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359079)) (node (node (lf 125906229436579) (lf 9371909858729212428340) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947084) (lf 1144039658134372452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089199) (lf 7969876227838769135638) (lf 2089199) (lf 2089199)) (lf 918833288956182580))) (node (node (node (lf 122887) (lf 1035945571099918422) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 7896125300132025040954) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 1022435873407041568) (lf 8120967257) (lf 8120967257)) (node (lf 141304358953151) (lf 855785090444673080) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 9731956877) (lf 8264952087519248678956) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124557991190806554) (lf 8265123241897275113548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345375905) (lf 6493893502061884063756) (lf 141302345375905) (lf 141302345375905)) (lf 3350935)) (node (node (lf 14698373275) (lf 8855473077860397006892) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 1026938370838528086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 1153049057485979662) (lf 909355) (lf 909355)) (lf 3473779)) (node (node (lf 15503515811) (lf 9371972909123995729972) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1022407284762116108) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 1153018271965249562) (lf 132506789224625) (lf 132506789224625)) (lf 123154362794038))) (node (node (node (lf 1187973) (lf 1135026961791287386) (lf 1187973) (lf 1187973)) (node (lf 12148170915) (lf 1144016568389845050) (lf 12148170915) (lf 12148170915)) (node (lf 137453651968154) (lf 124805710577702) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162371) (lf 1153029269497610302) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 1144008871808253996) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 8855473095452583051340) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206660) (lf 5534689832924518449166) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3178833)) (node (node (lf 4228128791) (lf 1144013269854765108) (lf 4228128791) (lf 4228128791)) (node (lf 7047028805) (lf 8486529214475047567450) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1153029266679037972) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 15637749925) (lf 102262634922038) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353737) (lf 1022408384407977998) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 7969822190140798730272) (lf 2007219) (lf 2007219)) (lf 1026922978548154426)))) (node (node (node (node (lf 286731) (lf 1080976069681348684) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 117655797940278) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241853509) (lf 1022431474555158548) (lf 6241853509) (lf 6241853509)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 125353386246244) (lf 13624369291) (lf 13624369291)) (node (lf 1098977826827436180) (lf 9371954898024021098554) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794703) (lf 1022424880303865918) (lf 794703) (lf 794703)) (node (lf 3195157) (lf 972891874896052304) (lf 3195157) (lf 3195157))) (node (node (lf 117657945956486) (lf 9371864818334892130348) (lf 117657945956486) (lf 117657945956486)) (node (lf 401441) (lf 119854821228622) (lf 401441) (lf 401441)) (node (lf 9076843046387410583718) (lf 7010483402019495477262) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151)) (node (node (lf 2885984291) (lf 981883680853704756) (lf 2885984291) (lf 2885984291)) (node (lf 14698520779) (lf 9298194964217533874272) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 1153012774138593302) (lf 15906480301) (lf 15906480301)) (lf 963864887317676076))) (node (node (node (lf 1597587) (lf 131948912164871) (lf 1597587) (lf 1597587)) (node (lf 16040468647) (lf 125352379449398) (lf 16040468647) (lf 16040468647)) (node (lf 118211661586583) (lf 1022425977399590938) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 7969876242132420296752) (lf 2089211) (lf 2089211))) (node (node (lf 79174434898054) (lf 138547391594616) (lf 79174434898054) (lf 79174434898054)) (node (lf 8120639543) (lf 963882476215320652) (lf 8120639543) (lf 8120639543)) (node (lf 6510321697) (lf 124808529150032) (lf 6510321697) (lf 6510321697)) (lf 3211569)) (node (node (lf 10805780629) (lf 8855419034664868462636) (lf 10805780629) (lf 10805780629)) (node (lf 125907840344261) (lf 1144046255204073550) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 1153022669206519822) (lf 132506789388457) (lf 132506789388457)) (lf 3309929)) (node (node (lf 8412490009117514285188) (lf 8855419039062914973748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 1135033558257041510) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 936831192039817238) (lf 62129454063665) (lf 62129454063665)) (lf 98964972961844))) (node (node (node (lf 1171591) (lf 1135024762768031830) (lf 1171591) (lf 1171591)) (node (lf 11216124826914660876304) (lf 8486421110491804434490) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509721) (lf 1022408385884373028) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153061709118619838) (lf 1153029269094957112) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805715085) (lf 810742498980167724) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998013082) (lf 981896877006602316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140752589553824) (lf 1153003977374351372) (lf 140752589553824) (lf 140752589553824)) (lf 3227973)) (node (node (lf 10403094669) (lf 1135001672419835948) (lf 10403094669) (lf 10403094669)) (node (lf 963880284776317062) (lf 1080981566367072342) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958125) (lf 6789122476433113088020) (lf 1958125) (lf 1958125)) (lf 3408249)) (node (node (lf 3825541159) (lf 9372026952319524274228) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 1022421578413490188) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 1153035864151556122) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 138547391594550))) (node (node (node (lf 1253521) (lf 1144034161180262490) (lf 1253521) (lf 1253521)) (node (lf 1482805) (lf 8486466146488078221370) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 1022435874480783408) (lf 68725987057755) (lf 68725987057755)) (node (lf 3547567) (lf 140750239793214) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 8043618180232095678508) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 9298239989218691383372) (lf 516151) (lf 516151)) (node (lf 134705812644005) (lf 5903633721598635327502) (lf 134705812644005) (lf 134705812644005)) (lf 3342673)) (node (node (lf 516129) (lf 8043618184630142189620) (lf 516129) (lf 516129)) (node (lf 13490512069) (lf 9371972930014716657754) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 140747421220884) (lf 7584194605) (lf 7584194605)) (lf 3383707)) (node (node (lf 3020251171) (lf 963882476215304246) (lf 3020251171) (lf 3020251171)) (node (lf 1080978823225868432) (lf 1022424877082640398) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 7674701306558673305632) (lf 2056419) (lf 2056419)) (lf 102263507845178)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135019265209892940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1026940568519524406) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456747098180) (lf 140752723279892) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 66528440295513) (lf 7969876235535350530084) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9887797105876965343236) (lf 1080990363466727526) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 9298185936127558189114) (lf 31339772698647) (lf 31339772698647)) (node (lf 745559) (lf 1022425980218163268) (lf 745559) (lf 745559)) (node (lf 3162391) (lf 140753058463836) (lf 3162391) (lf 3162391))) (node (node (lf 2214797335) (lf 1080958476085739564) (lf 2214797335) (lf 2214797335)) (node (lf 97322144410151951708749891) (lf 123153356161102) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500755045) (lf 720654011879129102) (lf 66527500755045) (lf 66527500755045)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 98964100202548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 9372081019704308629600) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735143) (lf 8560081966206000955414) (lf 8523735143) (lf 8523735143)) (lf 1080958477495304236))) (node (node (node (lf 172037) (lf 138547391594574) (lf 172037) (lf 172037)) (node (lf 12819161231) (lf 126451891093558) (lf 12819161231) (lf 12819161231)) (node (lf 1108004270019068054) (lf 1022407286104293408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436586065690716) (lf 1153035865627951152) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3288473615) (lf 1144052852743716988) (lf 3288473615) (lf 3288473615)) (node (lf 12416614568) (lf 1035940071326990412) (lf 12416614568) (lf 12416614568)) (node (lf 53332555800657) (lf 124809066020952) (lf 53332555800657) (lf 53332555800657)) (lf 3424567)) (node (node (lf 14563942553) (lf 8412724198492798189612) (lf 14563942553) (lf 14563942553)) (node (lf 1026932878448541828) (lf 8855419057754612645974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 891790797719519246) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375473)) (node (node (lf 1368103) (lf 8412724202890844700724) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 1144046255204139120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488242360368) (lf 1153040261929697302) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1144013270325116980))) (node (node (node (lf 204817) (lf 1008926172358901850) (lf 204817) (lf 204817)) (node (lf 16174686353) (lf 9371864826031473524794) (lf 16174686353) (lf 16174686353)) (node (lf 119311374549144) (lf 1022431475628900388) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304359002337) (lf 936849883737489464) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14027071633) (lf 918828887084285996) (lf 14027071633) (lf 14027071633)) (node (lf 483373) (lf 8855446073854818779212) (lf 483373) (lf 483373)) (node (lf 843875) (lf 1153025967607234572) (lf 843875) (lf 843875)) (lf 3227975)) (node (node (lf 10738679948) (lf 918833285130797108) (lf 10738679948) (lf 10738679948)) (node (lf 1035945575395639430) (lf 1144031961552978006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 6789194534027151147028) (lf 1958115) (lf 1958115)) (lf 3506553)) (node (node (lf 7046766629) (lf 918836583665713206) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192781) (lf 1022435872064864268) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 6789194540624220913696) (lf 974931) (lf 974931)) (lf 918836587491065914))) (node (node (node (lf 1646745) (lf 123154362990688) (lf 1646745) (lf 1646745)) (node (lf 3825639445) (lf 9371909862027747311674) (lf 3825639445) (lf 3825639445)) (node (lf 6510321741) (lf 1022421581366280248) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 1153035866970128452) (lf 3227913) (lf 3227913))) (node (node (lf 3556941843) (lf 8855274919476792344620) (lf 3556941843) (lf 3556941843)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 7231799294908138962958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473749)) (node (node (lf 221199) (lf 8855274923874838855732) (lf 221199) (lf 221199)) (node (lf 14027399365) (lf 1080983765390327898) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 7969687076654419230742) (lf 8389501005) (lf 8389501005)) (lf 8926117895)) (node (node (lf 11611234467) (lf 1035940071326974006) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 124804099964942) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1153025968949411872) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144016568389681157)))) (node (node (node (node (lf 1138823) (lf 117653516173319) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1135026961187029046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531274456746983444) (lf 1022425977131155478) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 1693419988264484920) (lf 140748629180454) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 13758472331) (lf 1144040757645852679) (lf 13758472331) (lf 13758472331)) (node (lf 65424633159703) (lf 9298194943326812946490) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523538511) (lf 1044959921273897028) (lf 8523538511) (lf 8523538511)) (lf 3195173)) (node (node (lf 5972893717) (lf 8265105209906579554348) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 1080989262411497550) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 7305658328797149446158) (lf 66527500738633) (lf 66527500738633)) (lf 3424613)) (node (node (lf 88255274414891845003001860) (lf 8265105214304626065460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140365) (lf 9371981942711529554020) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114734831) (lf 7305739397988488773654) (lf 17114734831) (lf 17114734831)) (lf 1144008872278605868))) (node (node (node (lf 1220741) (lf 981902375571374166) (lf 1220741) (lf 1220741)) (node (lf 1071953479747289230) (lf 138546787582006) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777753) (lf 1022421579755667488) (lf 1777753) (lf 1777753)) (node (lf 140754468946156) (lf 140749300269104) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5435957261) (lf 7527082324569524437036) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 8486466156383682871372) (lf 101716906541208) (lf 101716906541208)) (node (lf 12986944727638820388896) (lf 127558583386204) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440955)) (node (node (lf 12550627475) (lf 9371954890327439704108) (lf 12550627475) (lf 12550627475)) (node (lf 56630151012419) (lf 8855446079352376918102) (lf 56630151012419) (lf 56630151012419)) (node (lf 893003) (lf 1153035863346249742) (lf 893003) (lf 893003)) (lf 3482023)) (node (node (lf 10847144904496058220550) (lf 9371954894725486215220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062963875027648652) (lf 1022395190134030348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419347153) (lf 7010483408616565243930) (lf 141303419347153) (lf 141303419347153)) (lf 112159112134710))) (node (node (node (lf 1187975) (lf 1080983766262743130) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 1035930175722340410) (lf 3691421747) (lf 3691421747)) (node (lf 6241869851) (lf 1022421580158320678) (lf 6241869851) (lf 6241869851)) (node (lf 141304291885280) (lf 1044936275599786040) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1812111379) (lf 1008900880973873196) (lf 1812111379) (lf 1812111379)) (node (lf 434221) (lf 8855464088253328293964) (lf 434221) (lf 434221)) (node (lf 1859779) (lf 972854491500707852) (lf 1859779) (lf 1859779)) (lf 3440973)) (node (node (lf 2214813711) (lf 1008905279020384308) (lf 2214813711) (lf 2214813711)) (node (lf 5973286983) (lf 8855446081551400173658) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 828743701471100948) (lf 1859755) (lf 1859755)) (lf 3375485)) (node (node (lf 12416524455) (lf 1008908577555300406) (lf 12416524455) (lf 12416524455)) (node (lf 123709085556937) (lf 1022399588314824718) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 1153018272367902752) (lf 2023669) (lf 2023669)) (lf 963872583899070522))) (node (node (node (lf 1812045835) (lf 1144037459110920199) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740197) (lf 981886981401952314) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510305367) (lf 1022435875017654328) (lf 6510305367) (lf 6510305367)) (node (lf 3195149) (lf 1153049061109858372) (lf 3195149) (lf 3195149))) (node (node (lf 810731505810817156) (lf 918828887218683948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516153) (lf 1080981565829988430) (lf 516153) (lf 516153)) (node (lf 108203214782563847118798918) (lf 1153003977508569102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681)) (node (node (lf 516119) (lf 918833285265195060) (lf 516119) (lf 516119)) (node (lf 15638077641) (lf 1144034160576233562) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 6789122477532624715798) (lf 16980517101) (lf 16980517101)) (lf 94566925910060)) (node (node (lf 1532075) (lf 125351037091894) (lf 1532075) (lf 1532075)) (node (lf 14430134467) (lf 1022399588717477908) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 7969930276531855818784) (lf 8523817079) (lf 8523817079)) (lf 112159112151116))))) (node (node (node (node (node (lf 155655) (lf 1026932874152804428) (lf 155655) (lf 155655)) (node (lf 26941055131685) (lf 1008923970718318646) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973368901) (lf 1022418280415428628) (lf 5973368901) (lf 5973368901)) (node (lf 8523800631) (lf 1153040262600785952) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403045515) (lf 1080989263955099748) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476296319140) (lf 8855446063959214129210) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523620439) (lf 140749837197368) (lf 8523620439) (lf 8523620439)) (node (lf 3162383) (lf 1153040265150922822) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 8855355984270085161004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228259873) (lf 1026940568519524430) (lf 4228259873) (lf 4228259873)) (node (lf 135805189808295) (lf 1153006176531857422) (lf 135805189808295) (lf 135805189808295)) (lf 3490139)) (node (node (lf 15100813457) (lf 9298077846437966217268) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 9298185957018279116896) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 720658409925640214) (lf 15906676909) (lf 15906676909)) (lf 918828891043889196))) (node (node (node (lf 1335435) (lf 126450682937351) (lf 1335435) (lf 1335435)) (node (lf 12819243179) (lf 1144037459110920246) (lf 12819243179) (lf 12819243179)) (node (lf 48934106488855) (lf 1022405086678351898) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 8560118009296671146032) (lf 1007707) (lf 1007707))) (node (node (lf 5301739535) (lf 1135039056553410672) (lf 5301739535) (lf 5301739535)) (node (lf 3825655861) (lf 1135009369001230394) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 124807858061382) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 10805780631) (lf 9371909854331165917228) (lf 10805780631) (lf 10805780631)) (node (lf 6778626117) (lf 1144040757645852750) (lf 6778626117) (lf 6778626117)) (node (lf 108807751456828358694338600) (lf 7305739393590442262542) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424615)) (node (node (lf 99517413531813) (lf 8265123228703135580212) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939107644646129676) (lf 9372081021903331885156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 882787996511272982) (lf 1974385) (lf 1974385)) (lf 1008905281637974068))) (node (node (node (lf 188423) (lf 1080981567373705302) (lf 188423) (lf 188423)) (node (lf 7583703085) (lf 8043699252721969889338) (lf 7583703085) (lf 7583703085)) (node (lf 8120901657) (lf 124805307924512) (lf 8120901657) (lf 8120901657)) (node (lf 141304358887615) (lf 1153025970560024632) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805715087) (lf 8412526040109193527340) (lf 10805715087) (lf 10805715087)) (node (lf 105015911276699) (lf 8412697194487219961932) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589619408) (lf 1152999579327774732) (lf 140752589619408) (lf 140752589619408)) (lf 3522881)) (node (node (lf 981886983751221386) (lf 9298194935630231552044) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768226848774) (lf 9298185951520720978006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 5903633724897170210836) (lf 811083) (lf 811083)) (lf 3506547)) (node (node (lf 1035920284480454790) (lf 8855473082258443518004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465167) (lf 1022408384273760268) (lf 5436465167) (lf 5436465167)) (node (lf 141303419117745) (lf 7969822186842263846938) (lf 141303419117745) (lf 141303419117745)) (lf 125353251864630))) (node (node (node (lf 1253509) (lf 1135026961925505114) (lf 1253509) (lf 1253509)) (node (lf 12148170899) (lf 8043744288718243676218) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 140752723427366) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260675) (lf 1153035866567475262) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 7527109346167288709164) (lf 10403111059) (lf 10403111059)) (node (lf 4228341815) (lf 1035940072535146572) (lf 4228341815) (lf 4228341815)) (node (lf 13134568226422340206628) (lf 5903624714399380570126) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3211601)) (node (node (lf 270359) (lf 7527109350565335220276) (lf 270359) (lf 270359)) (node (lf 5973352521) (lf 8855464095949909688410) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 1153030366190682132) (lf 7584194661) (lf 7584194661)) (lf 3506557)) (node (node (lf 12416589993) (lf 1135009369000722486) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353681) (lf 1022413881966198798) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 828750298540867616) (lf 2023651) (lf 2023651)) (lf 1026922978682372154)))) (node (node (node (node (lf 548875) (lf 1080976069815566412) (lf 548875) (lf 548875)) (node (lf 3288702989) (lf 1135024762163740726) (lf 3288702989) (lf 3288702989)) (node (lf 6241853461) (lf 1022435872601735188) (lf 6241853461) (lf 6241853461)) (node (lf 17114783975) (lf 828752497564123172) (lf 17114783975) (lf 17114783975))) (node (node (lf 7453250302387237781643) (lf 1135032459483644004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296204436) (lf 8486529196882861523002) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1040481) (lf 1022431477373730878) (lf 1040481) (lf 1040481)) (node (lf 3227925) (lf 1153040265822011472) (lf 3227925) (lf 3227925))) (node (node (lf 117657878806662) (lf 963864884029276204) (lf 117657878806662) (lf 117657878806662)) (node (lf 3825606689) (lf 1135026961187029070) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 7231844330904412749838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 3422855203) (lf 1008905279020580916) (lf 3422855203) (lf 3422855203)) (node (lf 13758980235) (lf 9298240000213807661152) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 6789194535126662774806) (lf 7584211047) (lf 7584211047)) (lf 981879285692973100))) (node (node (node (lf 1597603) (lf 131950455947342) (lf 1597603) (lf 1597603)) (node (lf 12819243151) (lf 1135032458745249846) (lf 12819243151) (lf 12819243151)) (node (lf 135804116066455) (lf 1022431474957811738) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 882802290162434096) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 138547525812344) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 981896874993238092) (lf 8120639541) (lf 8120639541)) (node (lf 6510288977) (lf 1044959922079203408) (lf 6510288977) (lf 6510288977)) (lf 3375413)) (node (node (lf 12416393365) (lf 981879284820557868) (lf 12416393365) (lf 12416393365)) (node (lf 918844288368394372) (lf 138546787582030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461640) (lf 7674701296663068655630) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359083)) (node (node (lf 8412526037914533249156) (lf 981883682867068980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 1144040757646000230) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 1153035863883120662) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 98964099989511))) (node (node (node (lf 1237127) (lf 1135024762902249558) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 8855355991966666555450) (lf 11879686313) (lf 11879686313)) (node (lf 123159866687688) (lf 1022418281489170468) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153061709118554302) (lf 7674737348549831868472) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11879456909) (lf 9297969755648862617644) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 9298140910026889052236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214162190496) (lf 1153009474932572172) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293509)) (node (node (lf 10805747853) (lf 1144008871808794668) (lf 10805747853) (lf 10805747853)) (node (lf 1035937878814244998) (lf 9298239994716249522262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 1153009475469443092) (lf 1941731) (lf 1941731)) (lf 3424633)) (node (node (lf 7046766631) (lf 1135006070466347060) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412365) (lf 1022424876948422668) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107209818288) (lf 140747823874074) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 138547525812278))) (node (node (node (lf 1384593) (lf 1026943869403299936) (lf 1384593) (lf 1384593)) (node (lf 31339638579221) (lf 8855401027962940342330) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241869901) (lf 124806381666352) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 1153049060707205182) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 8264979109117012951084) (lf 14161240211) (lf 14161240211)) (node (lf 8523341879) (lf 9372026965513663807564) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 6493929531958414721038) (lf 128108474179749) (lf 128108474179749)) (lf 3375445)) (node (node (lf 1812127759) (lf 8264979113515059462196) (lf 1812127759) (lf 1812127759)) (node (lf 14027399367) (lf 8855473103149164445786) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 1153049057888632852) (lf 8389501029) (lf 8389501029)) (lf 3408255)) (node (node (lf 3959791659) (lf 981896874993221686) (lf 3959791659) (lf 3959791659)) (node (lf 1080987069898653840) (lf 1022425976594284558) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 7969849211738563002400) (lf 1859795) (lf 1859795)) (lf 102263642062906)))) (node (node (node (node (lf 1138821) (lf 1135019265344110668) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1035947767908483126) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531274456747098132) (lf 1022405086409916438) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 66528440164409) (lf 1153018272770555942) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 9887797121270128132100) (lf 126452897874022) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508519) (lf 9371972912422530613306) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523571279) (lf 1022431477776384068) (lf 8523571279) (lf 8523571279)) (lf 3211543)) (node (node (lf 5972893719) (lf 94566053691436) (lf 5972893719) (lf 5972893719)) (node (lf 13356277955) (lf 1135030259721961550) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 8560009904213916385294) (lf 57731273498697) (lf 57731273498697)) (lf 3514795)) (node (node (lf 1351717) (lf 1135006070466002996) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8855473108646722584676) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1153018271696814102) (lf 7449927759) (lf 7449927759)) (lf 94566926450732))) (node (node (node (lf 303109) (lf 138547525812302) (lf 303109) (lf 303109)) (node (lf 16040583311) (lf 1135033558256894006) (lf 16040583311) (lf 16040583311)) (node (lf 9076770979996205891734) (lf 1022408385615937568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 972874282710007856) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5435957263) (lf 1144052852877934716) (lf 5435957263) (lf 5435957263)) (node (lf 12416614552) (lf 112158239735884) (lf 12416614552) (lf 12416614552)) (node (lf 53332555800609) (lf 1044959922616074328) (lf 53332555800609) (lf 53332555800609)) (lf 3178809)) (node (node (lf 14564139161) (lf 8855446056262632734764) (lf 14564139161) (lf 14564139161)) (node (lf 1026932878649892996) (lf 981902374564741206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110232232) (lf 1153030365788028942) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408241)) (node (node (lf 56628540153895) (lf 8855446060660679245876) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707800064226900869260) (lf 9372081028500401651824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 140747555438614) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1144013270459334708))) (node (node (node (lf 335889) (lf 1026940570734198874) (lf 335889) (lf 335889)) (node (lf 132503030833297) (lf 981886979388588090) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008925627905540248) (lf 1022435873675477028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358904033) (lf 972878680756518968) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14027202705) (lf 94563234922540) (lf 14027202705) (lf 14027202705)) (node (lf 1024059) (lf 9298167931624653324364) (lf 1024059) (lf 1024059)) (node (lf 811075) (lf 7969876222341210996748) (lf 811075) (lf 811075)) (lf 3293511)) (node (node (lf 10335977612) (lf 98961281433652) (lf 10335977612) (lf 10335977612)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1153018271562596372) (lf 1958091) (lf 1958091)) (lf 3539321)) (node (node (lf 7046897705) (lf 102259816349750) (lf 7046897705) (lf 7046897705)) (node (lf 101553310987325458780586000) (lf 124803965747212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 7010555469509138186272) (lf 974899) (lf 974899)) (lf 918836587625283642))) (node (node (node (lf 1646761) (lf 1135030260326170720) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 8265123232001670463546) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 855785092525047864) (lf 8389402717) (lf 8389402717)) (node (lf 3260681) (lf 972885277826285636) (lf 3260681) (lf 3260681))) (node (node (lf 10182836929063844724740) (lf 837764096744439852) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341879) (lf 981902372551442510) (lf 8523341879) (lf 8523341879)) (node (lf 8707908163813707907236) (lf 7969669057857863204878) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490133)) (node (node (lf 516123) (lf 837768494790950964) (lf 516123) (lf 516123)) (node (lf 14564270277) (lf 9298239996915272777818) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 693636812161368086) (lf 8389500973) (lf 8389500973)) (lf 138547525812229)) (node (node (lf 12550774955) (lf 1135019264605519926) (lf 12550774955) (lf 12550774955)) (node (lf 712787) (lf 1044959917650018318) (lf 712787) (lf 712787)) (node (lf 16980549861) (lf 1153029267484344352) (lf 16980549861) (lf 16980549861)) (lf 1144016568860000314)))) (node (node (node (node (lf 1204359) (lf 117656804573262) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 1144034160575987766) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 972859989528608790) (lf 1761367) (lf 1761367)) (node (lf 1693419988264353848) (lf 7010591507102250238000) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 11611021453) (lf 1144040758250029158) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407855654) (lf 9371981919621785370682) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712783) (lf 140752723673156) (lf 712783) (lf 712783)) (lf 3227941)) (node (node (lf 3825475609) (lf 8412679162496524402732) (lf 3825475609) (lf 3825475609)) (node (lf 14161633475) (lf 125352379449422) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 1153012773601722382) (lf 66527500738601) (lf 66527500738601)) (lf 3457381)) (node (node (lf 99517145063587) (lf 8855401024664405458996) (lf 99517145063587) (lf 99517145063587)) (node (lf 51132458639373) (lf 9298240002412830916708) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974511) (lf 7969822184643240591382) (lf 1974511) (lf 1974511)) (lf 1144008872412823596))) (node (node (node (lf 1351813) (lf 1008923973201428566) (lf 1351813) (lf 1351813)) (node (lf 1071961176731369614) (lf 139646433427510) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510288983) (lf 1022424878290599968) (lf 6510288983) (lf 6510288983)) (node (lf 139105000128748) (lf 1153049059767681072) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3288604689) (lf 810742496161595436) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 8855401037858544992332) (lf 1531963) (lf 1531963)) (node (lf 141302345441489) (lf 17180680284) (lf 141302345441489) (lf 141302345441489)) (lf 3522875)) (node (node (lf 14698111123) (lf 1026915281094344748) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 9298167937122211463254) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 972855591012335630) (lf 892971) (lf 892971)) (lf 3359091)) (node (node (lf 88859811120682653817520134) (lf 8486529193584326639668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 1022399588180606988) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 1153009475872096282) (lf 132507057660081) (lf 132507057660081)) (lf 112159246352438))) (node (node (node (lf 1253511) (lf 1080983766396960858) (lf 1253511) (lf 1253511)) (node (lf 3959857203) (lf 1080966172667134010) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 1022424878693253158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1157564759124345056) (lf 140749837140024) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1812127763) (lf 1026915279751790636) (lf 1812127763) (lf 1812127763)) (node (lf 1024053) (lf 1026932873280389196) (lf 1024053) (lf 1024053)) (node (lf 1859747) (lf 1153040261258608652) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 4228128795) (lf 1026919677798301748) (lf 4228128795) (lf 4228128795)) (node (lf 7047028807) (lf 1008926171352268890) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 8560117993903508357140) (lf 2056395) (lf 2056395)) (lf 3391869)) (node (node (lf 15637749927) (lf 1026922976333217846) (lf 15637749927) (lf 15637749927)) (node (lf 132505178579145) (lf 1022401787338113038) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056437) (lf 7010591498306157215776) (lf 2056437) (lf 2056437)) (lf 981886982274367546))) (node (node (node (lf 1812062219) (lf 1144037459715145824) (lf 1812062219) (lf 1812062219)) (node (lf 101716973625493) (lf 9298140900131284402234) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510305359) (lf 972878682836893752) (lf 6510305359) (lf 6510305359)) (node (lf 3244301) (lf 936857580318883910) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 7896125292435443646508) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 117655797940302) (lf 516145) (lf 516145)) (node (lf 108203214782563847118798886) (lf 5903651735997144842254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 516111) (lf 8043699249423435006004) (lf 516111) (lf 516111)) (node (lf 15638143177) (lf 9372081016405773746266) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 7010483406417541988374) (lf 16175177933) (lf 16175177933)) (lf 94567060127788)) (node (node (lf 1400971) (lf 131948912164918) (lf 1400971) (lf 1400971)) (node (lf 14430134419) (lf 1022401787740766228) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 936836689597956128) (lf 8121147495) (lf 8121147495)) (lf 112159246368844))))) (node (node (node (node (node (lf 286727) (lf 1026932874287022156) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 1026938369496236086) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241804357) (lf 1022424877485293588) (lf 6241804357) (lf 6241804357)) (node (lf 7986798679) (lf 140748226527264) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624270987) (lf 125353252028516) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319124) (lf 1008908579166224442) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794711) (lf 140752723574840) (lf 794711) (lf 794711)) (node (lf 3211535) (lf 140750776664134) (lf 3211535) (lf 3211535))) (node (node (lf 83573018345606) (lf 918828890037256236) (lf 83573018345606) (lf 83573018345606)) (node (lf 466993) (lf 1035947767908483150) (lf 466993) (lf 466993)) (node (lf 9076870068535266394310) (lf 6493974567954688507918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291)) (node (node (lf 123156108083344) (lf 9371864822732938641460) (lf 123156108083344) (lf 123156108083344)) (node (lf 5302214667) (lf 9371972933313251541088) (lf 5302214667) (lf 5302214667)) (node (lf 16980484301) (lf 8560009908611962896406) (lf 16980484301) (lf 16980484301)) (lf 94566926106668))) (node (node (node (lf 1597579) (lf 126452897726542) (lf 1597579) (lf 1597579)) (node (lf 12819243175) (lf 1035953265466703926) (lf 12819243175) (lf 12819243175)) (node (lf 5839052823) (lf 1022413882771505178) (lf 5839052823) (lf 5839052823)) (node (lf 1007675) (lf 1153022671488221232) (lf 1007675) (lf 1007675))) (node (node (lf 5301723147) (lf 1144046255673950320) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136309) (lf 1144016568390189114) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321753) (lf 1044959921408114758) (lf 6510321753) (lf 6510321753)) (lf 3309863)) (node (node (lf 12416393367) (lf 8265123224305089069100) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 131949449314382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 7674674275065304383502) (lf 132506789404901) (lf 132506789404901)) (lf 3457383)) (node (node (lf 125906229502117) (lf 8412697181293080428596) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 9298240003512342544486) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 891795195766030358) (lf 62129856913457) (lf 62129856913457)) (lf 1026919680013271092))) (node (node (node (lf 319495) (lf 117656670634070) (lf 319495) (lf 319495)) (node (lf 7583703081) (lf 8265060181606887161914) (lf 7583703081) (lf 7583703081)) (node (lf 103972048137830297584074776) (lf 1044959918857977888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153061709118619886) (lf 7969876246530466807864) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11879456911) (lf 8486313016404165951532) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998078634) (lf 8486484170782192386124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709555343520) (lf 6789068428839538032652) (lf 123709555343520) (lf 123709555343520)) (lf 3547567)) (node (node (lf 10805797013) (lf 9298239971626505338924) (lf 10805797013) (lf 10805797013)) (node (lf 127008023060679) (lf 9371972927815693402198) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 7969669061156398088212) (lf 811051) (lf 811051)) (lf 3252619)) (node (node (lf 2751782949) (lf 9298194940028278063156) (lf 2751782949) (lf 2751782949)) (node (lf 5302181903) (lf 1022413881831981068) (lf 5302181903) (lf 5302181903)) (node (lf 9445818464107210014928) (lf 1153022670011826202) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 131950321729590))) (node (node (node (lf 1384581) (lf 1144034161046044762) (lf 1384581) (lf 1384581)) (node (lf 12550824099) (lf 8265105217603160948794) (lf 12550824099) (lf 12550824099)) (node (lf 1126020317460381850) (lf 1022418282294476848) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 972881979291402302) (lf 3416479) (lf 3416479))) (node (node (lf 12013723795) (lf 837764093925867564) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 9371981929517390020684) (lf 516155) (lf 516155)) (node (lf 13134568224772871192612) (lf 1153002877996924942) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244369)) (node (node (lf 4228128783) (lf 837768491972378676) (lf 4228128783) (lf 4228128783)) (node (lf 7047094345) (lf 1026940569861783642) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 1153035863748902932) (lf 8389533805) (lf 8389533805)) (lf 3539325)) (node (node (lf 15637815465) (lf 1144016568389681206) (lf 15637815465) (lf 15637815465)) (node (lf 1080987069898653896) (lf 1022418280012775438) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023635) (lf 8560118000500578123808) (lf 2023635) (lf 2023635)) (lf 1080966174076698682)))) (node (node (node (node (lf 286739) (lf 112159112495180) (lf 286739) (lf 286739)) (node (lf 3020201997) (lf 1144031961552699446) (lf 3020201997) (lf 3020201997)) (node (lf 5973254165) (lf 124804502618132) (lf 5973254165) (lf 5973254165)) (node (lf 17114783959) (lf 8560118002699601379364) (lf 17114783959) (lf 17114783959))) (node (node (lf 1155085) (lf 1144039658604183652) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 8855464078357723643962) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107619407) (lf 104460249169982) (lf 6107619407) (lf 6107619407)) (node (lf 3277077) (lf 140751447752784) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 981879282807193644) (lf 1253401) (lf 1253401)) (node (lf 1441185969377509408) (lf 1144034160575987790) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1908841) (lf 7674566188674247294990) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 11208532131) (lf 1026919677798498356) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1135030259722158176) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 7969786155846221561878) (lf 8523751535) (lf 8523751535)) (lf 1008900883591462956))) (node (node (node (lf 7158066364012550996100) (lf 8926462030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583345) (lf 1144039658134208566) (lf 16040583345) (lf 16040583345)) (node (lf 1108004270019068102) (lf 1022435873004388378) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 1153029268558086192) (lf 2056379) (lf 2056379))) (node (node (lf 1140973581) (lf 139646903238776) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 1008918473160114252) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510288929) (lf 140752723771472) (lf 6510288929) (lf 6510288929)) (lf 3359031)) (node (node (lf 14563877013) (lf 9298140892434703007788) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 139646433427534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 1153025967741452302) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457387)) (node (node (lf 8412526040113556504708) (lf 9298140896832749518900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 9372081023002843512934) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992432) (lf 972859989058846742) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1135006071070359604))) (node (node (node (lf 1368199) (lf 1144031961552699399) (lf 1368199) (lf 1368199)) (node (lf 16174686381) (lf 918836586618650682) (lf 16174686381) (lf 16174686381)) (node (lf 1008925627905540248) (lf 1022424878559035428) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1148555360443678910) (lf 7969885253729721565240) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14026940557) (lf 9371756731943835041836) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 9371927886321861476428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 1153018271025725452) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 87971266199692) (lf 9372080991117006307372) (lf 87971266199692) (lf 87971266199692)) (node (lf 8486466154191170060422) (lf 9372026971011221946454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 8560027921910960783380) (lf 1941707) (lf 1941707)) (lf 3449251)) (node (node (lf 3288670245) (lf 1144013269855305780) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 1022425976460066828) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 1153049058291286042) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 139646903238710))) (node (node (node (lf 1646737) (lf 1035951068658057312) (lf 1646737) (lf 1646737)) (node (lf 29140480991253) (lf 963872582892437562) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369947) (lf 140752723509296) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 8412553061706957799468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1040447) (lf 1135019264605880396) (lf 1040447) (lf 1040447)) (node (lf 134705543946405) (lf 6789077437138304417806) (lf 134705543946405) (lf 134705543946405)) (lf 3391829)) (node (node (lf 4228079639) (lf 8412553066105004310580) (lf 4228079639) (lf 4228079639)) (node (lf 14564270279) (lf 9298194960918998990938) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 5903651740395191353366) (lf 7315693645) (lf 7315693645)) (lf 3441023)) (node (node (lf 10994520700901422022666) (lf 1008918473160097846) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1080987069898621072) (lf 1022431474152505358) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859763) (lf 855771896305139744) (lf 1859763) (lf 1859763)) (lf 1135009369605242938)))) (node (node (node (node (lf 1204357) (lf 1144026464464650316) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 1080983764853276726) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257321074708) (lf 1022421579084578838) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 66527500640313) (lf 882796792604295206) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887797121270329483268) (lf 1135033558995271782) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 30239992635415) (lf 8855473085556978401338) (lf 30239992635415) (lf 30239992635415)) (node (lf 745551) (lf 1022435875822960708) (lf 745551) (lf 745551)) (lf 3326231)) (node (node (lf 2214797333) (lf 1135001672419491884) (lf 2214797333) (lf 2214797333)) (node (lf 13624713411) (lf 1144037459110920270) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1153009475066789902) (lf 66528037642343) (lf 66528037642343)) (lf 3375461)) (node (node (lf 55528894341157) (lf 1144013269854961716) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 1035953266674679908) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 7010591492808599076886) (lf 8523735119) (lf 8523735119)) (lf 1135001673023848492))) (node (node (node (lf 565253) (lf 139646433083399) (lf 565253) (lf 565253)) (node (lf 855780697633505422) (lf 1135039055815114806) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1108004270018969750) (lf 1022413883174158368) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606975724) (lf 1153040263674527792) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2214731789) (lf 810742494550982700) (lf 2214731789) (lf 2214731789)) (node (lf 101716906541208) (lf 1135019264605536332) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555735073) (lf 140751984681048) (lf 53332555735073) (lf 53332555735073)) (lf 3277113)) (node (node (lf 1269787) (lf 1008900882584829996) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9298140915524447191126) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 936826793993306126) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3441009)) (node (node (lf 56628540137507) (lf 1008905280631341108) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062963875027697804) (lf 1144052852273938552) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303419363537) (lf 1153049058022850582) (lf 141303419363537) (lf 141303419363537)) (lf 102263507337270))) (node (node (node (lf 598033) (lf 1026940570868416602) (lf 598033) (lf 598033)) (node (lf 1080961228892078224) (lf 1008908577555464250) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123159866572952) (lf 124805576359972) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304224686305) (lf 8560262128882793775160) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1204243) (lf 963864884029079596) (lf 1204243) (lf 1204243)) (node (lf 8389091381) (lf 9371954907919625748556) (lf 8389091381) (lf 8389091381)) (node (lf 1876195) (lf 1153029266142167052) (lf 1876195) (lf 1876195)) (lf 3342663)) (node (node (lf 10738630796) (lf 963869282075590708) (lf 10738630796) (lf 10738630796)) (node (lf 4899528773) (lf 8412724223781565628506) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 7231952420594004721684) (lf 1958059) (lf 1958059)) (lf 3187075)) (node (node (lf 11342766245) (lf 963872580610506806) (lf 11342766245) (lf 11342766245)) (node (lf 101553901350691461298454544) (lf 1044959917515800588) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 7969786161343779700768) (lf 679987) (lf 679987)) (lf 102263641718842))) (node (node (node (lf 7379454317793767374980) (lf 1135030260460388448) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557072917) (lf 8412697184591615311930) (lf 3557072917) (lf 3557072917)) (node (lf 68725987057741) (lf 1022424879901212728) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293449) (lf 1153040265016705092) (lf 3293449) (lf 3293449))) (node (node (lf 12147925139) (lf 9297996777246626889772) (lf 12147925139) (lf 12147925139)) (node (lf 17114325179) (lf 1008923970718318670) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 675618015605342222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211609)) (node (node (lf 4228046863) (lf 9297996781644673400884) (lf 4228046863) (lf 4228046863)) (node (lf 15638012101) (lf 9372026973210245202010) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 1153006177068728342) (lf 7315497005) (lf 7315497005)) (lf 810742499852582956)) (node (node (lf 11611234443) (lf 1144026463994478646) (lf 11611234443) (lf 11611234443)) (node (lf 745555) (lf 140752723230734) (lf 745555) (lf 745555)) (node (lf 16980549813) (lf 891800693324169248) (lf 16980549813) (lf 16980549813)) (lf 1144016568389681159)))) (node (node (node (node (lf 1335431) (lf 119855693643854) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1026943867054456886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587159) (lf 1022435872735952918) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693419987324829752) (lf 7231952435987167510576) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 13758505101) (lf 131950321795184) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407855638) (lf 1080966173204283450) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1040471) (lf 1022431477910601798) (lf 1040471) (lf 1040471)) (lf 3260709)) (node (node (lf 5972959257) (lf 8855401020266358947884) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 1135032458745249870) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 792711605917188110) (lf 66528037642313) (lf 66528037642313)) (lf 3506533)) (node (node (lf 99517413499043) (lf 963869284357554228) (lf 99517413499043) (lf 99517413499043)) (node (lf 100344827939109294114947140) (lf 9372026978707803340900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 1153022669743390742) (lf 17114718439) (lf 17114718439)) (lf 98964972421172))) (node (node (node (lf 1613957) (lf 1008923973335646294) (lf 1613957) (lf 1613957)) (node (lf 1071961176731336846) (lf 1144052852273938486) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8120901719) (lf 1022425977802244128) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 7231979461982978293816) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 7896017206044386557996) (lf 5436088337) (lf 5436088337)) (node (lf 4228341787) (lf 963882478497087564) (lf 4228341787) (lf 4228341787)) (node (lf 123709622460577) (lf 17181728860) (lf 123709622460577) (lf 123709622460577)) (lf 3244349)) (node (node (lf 12550627467) (lf 9298185928430976794668) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 9371954913417183887446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 1153040261392826382) (lf 909411) (lf 909411)) (lf 3391859)) (node (node (lf 11342766243) (lf 8855464075059188760628) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 1022401787203895308) (lf 5436465223) (lf 5436465223)) (node (lf 141303419314385) (lf 6789194537325686030362) (lf 141303419314385) (lf 141303419314385)) (lf 8926117942))) (node (node (node (lf 1384583) (lf 119855693889626) (lf 1384583) (lf 1384583)) (node (lf 3959873587) (lf 102262635085882) (lf 3959873587) (lf 3959873587)) (node (lf 137453652033738) (lf 1022431475763118118) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304291786976) (lf 1153049060304551992) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 3422773267) (lf 1080958476085542956) (lf 3422773267) (lf 3422773267)) (node (lf 1024045) (lf 9298185946023162839116) (lf 1024045) (lf 1024045)) (node (lf 1876069) (lf 140746884349964) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 270363) (lf 1080962874132054068) (lf 270363) (lf 270363)) (node (lf 5436416069) (lf 9298167939321234718810) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 1153022669609173012) (lf 1663147) (lf 1663147)) (lf 3416479)) (node (node (lf 11879653541) (lf 1035930175722176566) (lf 11879653541) (lf 11879653541)) (node (lf 132506252353741) (lf 1022405085873045518) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 7231952427191074488352) (lf 2007267) (lf 2007267)) (lf 981886982408585274))) (node (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 9371927876426256826426) (lf 134702591025301) (lf 134702591025301)) (node (lf 8523620443) (lf 101161714286648) (lf 8523620443) (lf 8523620443)) (node (lf 3260685) (lf 8560226107782356140102) (lf 3260685) (lf 3260685))) (node (node (lf 3691192343) (lf 8043699245025388494892) (lf 3691192343) (lf 3691192343)) (node (lf 516129) (lf 1135024762163740750) (lf 516129) (lf 516129)) (node (lf 131407277777095) (lf 7010456380421731205134) (lf 131407277777095) (lf 131407277777095)) (lf 3391835)) (node (node (lf 1318945) (lf 8265060178308352278580) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8486529217773582450784) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 7231844335302459260950) (lf 16175177901) (lf 16175177901)) (lf 837764097616855084)) (node (node (lf 12550758563) (lf 8053702710) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1022405086275698708) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1153035864554209312) (lf 8121147479) (lf 8121147479)) (lf 963882479503720524))))) (node (node (node (node (node (lf 155659) (lf 1035940073541779532) (lf 155659) (lf 155659)) (node (lf 3288703013) (lf 1080981565829988406) (lf 3288703013) (lf 3288703013)) (node (lf 5570600981) (lf 1022425976996937748) (lf 5570600981) (lf 5570600981)) (node (lf 7986798647) (lf 1153049058693939232) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476885643) (lf 125352379449351) (lf 11476885643) (lf 11476885643)) (node (lf 9002839869819446395028) (lf 9298167921729048674362) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523620431) (lf 140749837393976) (lf 8523620431) (lf 8523620431)) (node (lf 3178773) (lf 1153049061244076102) (lf 3178773) (lf 3178773))) (node (node (lf 963853893275631750) (lf 9298077842039919706156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 466977) (lf 1080983764853276750) (lf 466977) (lf 466977)) (node (lf 9076870068535266394278) (lf 6789122473134578204686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383)) (node (node (lf 2617548835) (lf 963869282075787316) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 8855473106447699329120) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 1153009475603660822) (lf 16980484269) (lf 16980484269)) (lf 94567060324396))) (node (node (node (lf 1335443) (lf 131950321729614) (lf 1335443) (lf 1335443)) (node (lf 11879637135) (lf 1080989262411497526) (lf 11879637135) (lf 11879637135)) (node (lf 119311441649815) (lf 1022424877887946778) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 1153025970023153712) (lf 2072827) (lf 2072827))) (node (node (lf 9961593089371192508422) (lf 1144046255808168048) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3825655833) (lf 9372080998813587701818) (lf 3825655833) (lf 3825655833)) (node (lf 6510321745) (lf 1022435876628267088) (lf 6510321745) (lf 6510321745)) (lf 3162411)) (node (node (lf 14563877015) (lf 8412697176895033917484) (lf 14563877015) (lf 14563877015)) (node (lf 125907840311491) (lf 1135039055815114830) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 828740402936217614) (lf 132506789388489) (lf 132506789388489)) (lf 3260777)) (node (node (lf 6641602578041397330052) (lf 8486484157588052852788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 9372026979807314968678) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 1153030366324899862) (lf 62129856716849) (lf 62129856716849)) (lf 1080962875541815348))) (node (node (node (lf 581639) (lf 117656804851798) (lf 581639) (lf 581639)) (node (lf 7583703057) (lf 8412634134196832010298) (lf 7583703057) (lf 7583703057)) (node (lf 123709622509769) (lf 140752723378208) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099734106302) (lf 882806688208945208) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14026940559) (lf 8855247897879028072492) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372998078618) (lf 8855419052257054507084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589619360) (lf 1153002877862707212) (lf 140752589619360) (lf 140752589619360)) (lf 3490115)) (node (node (lf 10805797005) (lf 9372026947921477763116) (lf 10805797005) (lf 10805797005)) (node (lf 127008023044291) (lf 9298194958719975735382) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 1153003977911222292) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375481)) (node (node (lf 3288670247) (lf 9298239976024551850036) (lf 3288670247) (lf 3288670247)) (node (lf 100949364581849158054887438) (lf 828739303894351884) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818464107210014896) (lf 1153025968546758682) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 8926462006))) (node (node (node (lf 1646725) (lf 1144034160575987719) (lf 1646725) (lf 1646725)) (node (lf 12550824083) (lf 8412679170193105797178) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 1022424879364341808) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 1153040264614051902) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 7896044227642150830124) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 1080976068808933452) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 5682272792713718054926) (lf 134705812644037) (lf 134705812644037)) (lf 3260753)) (node (node (lf 270351) (lf 7896044232040197341236) (lf 270351) (lf 270351)) (node (lf 7047159881) (lf 9298185953719744233562) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 1153040261795479572) (lf 7584194637) (lf 7584194637)) (lf 3359103)) (node (node (lf 15637881001) (lf 112155421147190) (lf 15637881001) (lf 15637881001)) (node (lf 1008921229187940496) (lf 1022421578547707918) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 1153022670414479392) (lf 2023603) (lf 2023603)) (lf 1080966174210916410)))) (node (node (node (node (lf 548899) (lf 112159246712908) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 1008926169741606966) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241689621) (lf 1044959918052671508) (lf 6241689621) (lf 6241689621)) (node (lf 16577781975) (lf 1153025969217847332) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652990688889487364) (lf 1144039658738401380) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 1026922977675739194) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523571287) (lf 140752723623998) (lf 8523571287) (lf 8523571287)) (node (lf 3326229) (lf 140751984623704) (lf 3326229) (lf 3326229))) (node (node (lf 1677910037) (lf 1026915279751987244) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 1026943867054456910) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7969714093854136991758) (lf 62129454243941) (lf 62129454243941)) (lf 3473761)) (node (node (lf 11476967587) (lf 1080962874132250676) (lf 11476967587) (lf 11476967587)) (node (lf 14698504331) (lf 1144037459111116896) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 792716003963699222) (lf 7584211023) (lf 7584211023)) (lf 1026915281966759980))) (node (node (node (lf 106501) (lf 9060679758) (lf 106501) (lf 106501)) (node (lf 12819193999) (lf 1080990361923141686) (lf 12819193999) (lf 12819193999)) (node (lf 972895731106496662) (lf 124804905271322) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 1153030368069730352) (lf 2072701) (lf 2072701))) (node (node (lf 2214731791) (lf 139647037456504) (lf 2214731791) (lf 2214731791)) (node (lf 101716906541208) (lf 1026932871938031692) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510223393) (lf 118753900331096) (lf 6510223393) (lf 6510223393)) (lf 3408183)) (node (node (lf 12416458905) (lf 9371927868729675431980) (lf 12416458905) (lf 12416458905)) (node (lf 1026930679425286276) (lf 1144052852273938510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 1153029266276384782) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3285391)) (node (node (lf 8412526040113757855876) (lf 9371927873127721943092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1062963875027697860) (lf 1135039055815180400) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510795824) (lf 8560262110191096102934) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1135006071204577332))) (node (node (node (lf 1630343) (lf 1144031962157006934) (lf 1630343) (lf 1630343)) (node (lf 16174686377) (lf 9298077849736501100602) (lf 16174686377) (lf 16174686377)) (node (lf 123159866687640) (lf 1022425978070679588) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304359002353) (lf 7969930289725995352120) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11879587985) (lf 837764092583657516) (lf 11879587985) (lf 11879587985)) (node (lf 483381) (lf 8412724216084984234060) (lf 483381) (lf 483381)) (node (lf 827491) (lf 7231952416195958210572) (lf 827491) (lf 827491)) (lf 3211591)) (node (node (lf 10738679956) (lf 837768490630168628) (lf 10738679956) (lf 10738679956)) (node (lf 1035945575462789254) (lf 1135024762164019286) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 1153012774004375572) (lf 1941675) (lf 1941675)) (lf 3473785)) (node (node (lf 3825541157) (lf 9372080995515052818484) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818463007429755056) (lf 1153012774809681952) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 139647037456438))) (node (node (node (lf 1384601) (lf 123154228772960) (lf 1384601) (lf 1384601)) (node (lf 3825639461) (lf 9298122885732774887482) (lf 3825639461) (lf 3825639461)) (node (lf 68725718605901) (lf 855785090914435128) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 936856480807256132) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 8486340038001930223660) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 1144026463994839116) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 7010438366023221690382) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424597)) (node (node (lf 221207) (lf 8486340042399976734772) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 9371981937213971415130) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 7010456384819777716246) (lf 7315693613) (lf 7315693613)) (lf 3473791)) (node (node (lf 1417387) (lf 1026932871938015286) (lf 1417387) (lf 1417387)) (node (lf 8855446076609772716176) (lf 1022435872199081998) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1728691) (lf 8560145022098342395936) (lf 1728691) (lf 1728691)) (lf 1135009369739460666)))) (node (node (node (node (lf 1335429) (lf 1144026464598868044) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907620) (lf 119854821228598) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531274456344330260) (lf 1022424877619511318) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 1693419988264484952) (lf 1153040263003439142) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11610988683) (lf 1144040757645852677) (lf 11610988683) (lf 11610988683)) (node (lf 34638307581975) (lf 1035930176930496570) (lf 34638307581975) (lf 34638307581975)) (node (lf 1040475) (lf 124807723843652) (lf 1040475) (lf 1040475)) (lf 3178789)) (node (node (lf 3825410069) (lf 1144008871808450604) (lf 3825410069) (lf 3825410069)) (node (lf 13624729795) (lf 1035953265466703950) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 1153011674090078222) (lf 66528037642341) (lf 66528037642341)) (lf 3391845)) (node (node (lf 88253503491431971867082756) (lf 8043744285419708792884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 9298194966416557129828) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 7231952421693516349462) (lf 16175194343) (lf 16175194343)) (lf 1135001673158066220))) (node (node (node (lf 1155205) (lf 139647037456462) (lf 1155205) (lf 1155205)) (node (lf 1071961176731369638) (lf 1144046255204073526) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1108003719927611542) (lf 1022418281220735008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468946164) (lf 1044931877553274928) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3288473613) (lf 6862999537914772619308) (lf 3288473613) (lf 3288473613)) (node (lf 12416516248) (lf 1144026463994495052) (lf 12416516248) (lf 12416516248)) (node (lf 53332287299617) (lf 140752723837016) (lf 53332287299617) (lf 53332287299617)) (lf 3391803)) (node (node (lf 6107389979) (lf 9298167914032467279916) (lf 6107389979) (lf 6107389979)) (node (lf 56630151028807) (lf 9371927891819419615318) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 8560226076996030562318) (lf 909421) (lf 909421)) (lf 3457393)) (node (node (lf 10846928731713944436742) (lf 9298167918430513791028) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062962225558880396) (lf 124807724097604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507191877809) (lf 6789122479731647971354) (lf 132507191877809) (lf 132507191877809)) (lf 102263641554998))) (node (node (node (lf 79791760605869320014184452) (lf 1035947770123173978) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 1026922976333381690) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 140752723410980) (lf 1794139) (lf 1794139)) (node (lf 141304291885296) (lf 1153040264211398712) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1543675923) (lf 981879282806997036) (lf 1543675923) (lf 1543675923)) (node (lf 8389091373) (lf 8486529206778466173004) (lf 8389091373) (lf 8389091373)) (node (lf 1892579) (lf 1153035863212032012) (lf 1892579) (lf 1892579)) (lf 3375437)) (node (node (lf 2214813719) (lf 981883680853508148) (lf 2214813719) (lf 2214813719)) (node (lf 5436416071) (lf 8486511200076538052698) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 7969822183543728963604) (lf 1859787) (lf 1859787)) (lf 3219847)) (node (node (lf 11879653543) (lf 981886979388424246) (lf 11879653543) (lf 11879653543)) (node (lf 101553901350691461164236816) (lf 1022398488803180558) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13651140118577370775602) (lf 792721501521838112) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 963872583764852794))) (node (node (node (lf 1006739467) (lf 1144037459580928096) (lf 1006739467) (lf 1006739467)) (node (lf 11363446580124630417428) (lf 8855419042361449857082) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8389369933) (lf 972878681226281016) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 140750642446404) (lf 3178765) (lf 3178765))) (node (node (lf 12147957909) (lf 9371783753541599313964) (lf 12147957909) (lf 12147957909)) (node (lf 17047216314) (lf 1026938369496236110) (lf 17047216314) (lf 17047216314)) (node (lf 57731273252903) (lf 8559964868217642598414) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 188431) (lf 9371783757939645825076) (lf 188431) (lf 188431)) (node (lf 14564335817) (lf 1135026961187274842) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 6493974572352735019030) (lf 16175177957) (lf 16175177957)) (lf 810742499986800684)) (node (node (lf 1400995) (lf 119852807864374) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 140754333843470) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 1153030366995988512) (lf 16443547829) (lf 16443547829)) (lf 1144016568994218042)))) (node (node (node (node (lf 1597575) (lf 119855827861582) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 1080987063388209206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401671) (lf 124804636835862) (lf 5973401671) (lf 5973401671)) (node (lf 1024123) (lf 7969822198936891752496) (lf 1024123) (lf 1024123))) (node (node (lf 13758734477) (lf 131950456012912) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 9298239979323086733370) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1040463) (lf 972886377807675462) (lf 1040463) (lf 1040463)) (lf 3309861)) (node (node (lf 5973155865) (lf 963864886311043116) (lf 5973155865) (lf 5973155865)) (node (lf 6778560579) (lf 1144039658134208590) (lf 6778560579) (lf 6778560579)) (node (lf 66528037642281) (lf 1153018271159943182) (lf 66528037642281) (lf 66528037642281)) (lf 3539301)) (node (node (lf 125905692565667) (lf 9298122882434240004148) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827885064449117683724) (lf 1135032458745413732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958119) (lf 1153025968278323222) (lf 1958119) (lf 1958119)) (lf 837768495797583924))) (node (node (node (lf 1105927) (lf 1026938371845161046) (lf 1105927) (lf 1105927)) (node (lf 1071961176328683662) (lf 918836583800078394) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 66526963769431) (lf 1022431475360464928) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 7674701319752812838968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 8043591158634331406380) (lf 5436219409) (lf 5436219409)) (node (lf 3959775259) (lf 9371909871923351961676) (lf 3959775259) (lf 3959775259)) (node (lf 141302345441441) (lf 140753059471464) (lf 141302345441441) (lf 141302345441441)) (lf 3277117)) (node (node (lf 14698111115) (lf 9371972904725949218860) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 8486529212276024311894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 140747018567694) (lf 909387) (lf 909387)) (lf 3424627)) (node (node (lf 15503532199) (lf 9298185932829023305780) (lf 15503532199) (lf 15503532199)) (node (lf 44535523106831) (lf 1022405085738827788) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419314353) (lf 792718202986954778) (lf 141303419314353) (lf 141303419314353)) (lf 117656670355510))) (node (node (node (lf 1646727) (lf 119855828107354) (lf 1646727) (lf 1646727)) (node (lf 12550840499) (lf 1135009369000886330) (lf 12550840499) (lf 12550840499)) (node (lf 137453652033690) (lf 1022435873809694758) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304157569248) (lf 8560172060188781084734) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10134659219) (lf 1135001672419295276) (lf 10134659219) (lf 10134659219)) (node (lf 1423205655862738988) (lf 9371972922318135263308) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 57731139018789) (lf 1153049057351761932) (lf 57731139018789) (lf 57731139018789)) (lf 3457359)) (node (node (lf 2214780943) (lf 1135006070465806388) (lf 2214780943) (lf 2214780943)) (node (lf 5973286981) (lf 9371954915616207143002) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 1153025968144105492) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441021)) (node (node (lf 12416524453) (lf 1080966172666970166) (lf 12416524453) (lf 12416524453)) (node (lf 123709085556881) (lf 1022407284896333838) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 7674674284960909033504) (lf 2007251) (lf 2007251)) (lf 1008908580172857402))) (node (node (node (lf 10403029131) (lf 1035953267681312868) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 8412724206189379584058) (lf 134702322458773) (lf 134702322458773)) (node (lf 794715) (lf 124806918537272) (lf 794715) (lf 794715)) (node (lf 3293453) (lf 1153035867104346182) (lf 3293453) (lf 3293453))) (node (node (lf 3691175955) (lf 8265060173910305767468) (lf 3691175955) (lf 3691175955)) (node (lf 4228325425) (lf 1144031961552699470) (lf 4228325425) (lf 4228325425)) (node (lf 135805324288167) (lf 7969687072256372719630) (lf 135805324288167) (lf 135805324288167)) (lf 3440987)) (node (node (lf 794657) (lf 8412634130898297126964) (lf 794657) (lf 794657)) (node (lf 5302231115) (lf 8855464099248444571744) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 7674566193072293806102) (lf 16980484325) (lf 16980484325)) (lf 837764097751072812)) (node (node (lf 12550758539) (lf 138546787237942) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 1022407285298987028) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 972865486616985632) (lf 8121147447) (lf 8121147447)) (lf 981896878013235276))))))
set_option maxRecDepth 524288 in
private def p26810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bda160c625058118c630f863088b7188c22d44e3899e138a272c4cf09c93dd60278f74810b01240424edf80963b7a7adc6291eb53c660248f189eb3135c7ac4f618af63d82159c62d05651c4631487109e2718a4789472d8b421cb277ec6291df93b4e01c8ed29da3013c768444f8096113a779c6271de53b363158ecc9d9718b47654ec583aa3b1275bc1db1d6d070e02681c2869b013c1a64351809e0d421a5c04f06950d260278348869f013c1a746498c521922323c6290c8d192e314864a8c8b18a4322464d8c5219320d4c03b03511186315846088bf18ac22f42cd8c5a0b3222ec62b08b9118e31584628c6f189c31b419189b60642285c4d70a15041e02581068217012c085410980960422054c0490151028601b80a081f300e407c410580960412278c4d509e1142626b85088a0f135c283450589ae14120d3c03b034d06be01d81ae835700ec0d541ad807606b2196c03d06590cae01e832a866300f4198432f807a0cba199c03d06650b1631682c4858f18b416342c98c5a0b22165c62d059513ce26a84f289eb135427a463b8c4e18ea31cc6270c7118ce31386329eef01247bb4f718c3e3dc27b3c03b1ecd3d7e2be8f5e9e3b18ac78e4f8182fe3762330c66100213dfe1ab8f549efb015c07986890cdd3dee1548a3287f70d3426c83190be10fe61fc83fb0059022e2ac855701163bd27bcc155029e01fc0504f77818e02127bac3170695021604280a89ee7012402682389ee3188c3128a7a9edf127c24e8afc9edb013c2174f6b83e6051c10d4f699626124c5ae4f6780ba00740d54f659d321c523e8c4770fa13d8e17587789ec300dc01e83dd07711b7e39c86de9ebf00dc01d824d03de08627aec25905460a6a39fc74d07e21cfa7a9c0571ea602527adc5990c8d3d662cb85068e371ce438d4f578b2213e2338c7450ce2015a7aac3d51e733ce402b4f3b80ae3cec0cb4f3f8e321d343af46918eaa1a423abc12f1e7d1cf63ae873d0bad1a263ab86889ea719e43374f51884a0f1440d4f4f88ee2b027a6cf4d08f211ec23e8afe9e9b3d3458a848d16793d36247849315e93d2e59b848116193d267a4846708d62b4a7a4cb5d08e22b2a1f1c3e300e93d1e12d825d12bd1ac63a686b09e8b1d3439fc73f0bad1a0e3aa86829e870bdc11b4f359e863cd459a4f43891e126458546798eae19e27a0c1311e7f033c03a4f3d8136086a42ac31d0821214e42a885300e92bde247849315ed3cee34c866e9e7319c43a286e48d371d1434d4f37826601d279ac49315f93c96315846108be154c7924f339e3a118c2af83ff07fa07d4798c1f100593cbe068818500e20fb2796c26704ca0e2a395c6290b421caa795c0cf03091b1606980748d771b1435d4f29864639da392c7390e493c9e12082369e4b17943264f2381a60fbc790c07304a93c7e31686389e3b155c2f584629e370cec27c4f19818a02a278bc1e305713c561ba80749d4f18b40ff82cb1d2e09941338efe9d2718b431b86390bc23a9a339c67300ad07fe316855d03fa07fc749472d8c5a0bd432545018a0214c22a3c72d0a8d3c4e2cc86449dbb3b7431b4efd8c1a1912232c62d0bde09941338efd08c91d6e316814108c2117c2ae85ef05991996332875a9e230f342d74f0f83f2157a786c1351e113c2e1c5855e9e1318b40fc82f50b4219342f382cc9e0f18b40fc82f50b420b142f3864c9e0b07e4781c589013e086a37dc7690df51c462cc864a8ccf199c388444f81c6042a225c44b00e2113a4cec99d0936264221ac62d05ea1932217c4350bca10ba3b3c6210c621d9c31fc6210c02164431f4f018c9e191a395c2f50c8d19ae335872b0a8d1c0e33387028dfb1d7437e4eff871e3bf61c6802c87170e2c1c3802c9df717c418dc089063603ac0164ef9848616b277bc50f09f51c8e391876c9deb136426d802c8db71ce436d4ef38b0a18e236bc6d707453bc62d6875b0eba1cca398ce990e613bbe2c48ebe9ddb1634775c6210c7d3ba612185ae9dcf16042af4ee583f208ea76ac4d50b063afa3b3ced50ecd1c8e3a687229dc712544c84ee1813e087276fc12702093b762ef845c8daf1bec3b486d69db7273476cc49f13213b5e37d8ed58ed21d62769c0df01f119ce39786729da30c4c1a54ecf807a02041d480a0851700ec0ea818d03550a0614085e105153b361fb845e9d97097c1624ec986d60fa2763c5e70bde10b275bc50106de3ada762c18d03513b0e75f855f0c56050a760c36906d60eba75fc62d03e6157a75bc04d1d6d3af62d082f69d7707bc2c48eb98712157a75bc1c300560d3275ac04f06de01d2703ce070b5237f2759c14505113ac62df82b700e214ca34cc7570d31005e02680169d5b07547564eaf825e0612756c04d031a070a00bc1c3002e01d2755c057067a19b4366c7550d993aa61ec80748c6b189c2bf85f30c693a761bc807487d7188412e860305823a7431f43e587ca01b41f54ea78a9e0b12752c25f05111bae37d83f5064619ac375841089df13542774ea38c560e2423146c38c4e16141c4863b0bbe118a334c6690d853a8609b82c09d3f0c9c0164e9d8ed61ade3ae86b6856707cc16442b1856601bc1584e9b8556186a74cc7690ecd3a5e23185ef05953a5623884109d27118c1fe83ff005914b6034806f04a914ae29580730a59) (q (ReplayFast.packedGroup 6 0xec61dc854d0761428e13281fd0595428627b81b8a13f160c278509d824a425e0ec82b4a11300bc05c8662a107153c2ae83b4a03f16042bd901e8d8f17dc27a46958d8e1a527c0c59d0c993aae8448f931fa2168c2518f811d5605fc8418dfd1c0e12ac70190970a65420e7c9908902fe3aac2d1908300d2031c0849094a107128c1f64eab9f024224755817f1bfa381c255837b1c053aae1a9807300e23e04123824521120ddc1b5837109120adc841830b1c0637dc6f9909d023e011c18780351d55420e8418de6a13b380c20f8df6a13701cc8245095a12a345284cc073212f01bc226509582ee361a7c0d0891f263e04325817f1a2a05c40bb8dbb089e361a325c5a10456192a7c0d0891f01424e0988184a11342248498f930946112a849d0930956129c74750939d16129474650918a92154c1da508f8a5a0612846c5892029422e0388184a113128c843c5a31e5d4216039806b07d9420e2568e569de3159477850818a9a157410b507f8b0e41f62fa863aa03f079c80f50678232035c21181028183030483340e981d217c2274c4e90355001e0798007011d19fe34f867ea0f713ac197507980ee029a83bc07d018202a283ac1dd03553bc67788630a0e70a14144907183be06a2837c0cf1d5d3c5601e8f14a0db0d8c25b80bd1ea941ae4ba82d1119541a616c82cf11e9419e03e80a096af11cc2368b56a0cb0fdc21850638dda1d22826c6f90c311cde39b904ca0c323ac16e8a86a07b0b4c81e505f85ba239a82ec6230c422de282dc5ff0bfa282a82cc66f0e8d415e79f84e0a0ab04ac14450539942317c27b8cb2a0a301ac03482b8a09f049415b504d85a623ca39bc2dd05a22a8a391c3f908611806300863f0e461cda825c5e70bde10c2824c071056d411e300863f1f52411637c876ca087061c0cb5041842206a281fc32f075d40f61688920a0770b7416982db116d40e67c18b7ea06f1784165503587e619ba819c0f30d121a4a55dc3cb157540c60fc8eca859b0bd40fc872b0bce0b32817c56d202540b61c083a2a05704d4165502981c6041a813c259053940960f982c4a047296c1e58a4aa043064c271501f86f614d280ec19509c5406e12c8f44a03317d4319501783de086a80ac1ef0abd10d62d08434a0270c8c2725011834a0a22807c25f1fbd40364c083cb131d402e154861aa013135c30785f0a00f17dc277500580fa00b2801c121020940060d284f09fff183c2834ffd89a2181c7a24ffb84be0b1a7fcc66f0eb13e1e039806f08a93c6e2ae821a9d43049c08449fb9d4227ec7c386511e353bee32186411df63afa7fbc13108aa01b40c24ff5825e0ada3a8c6670ea13fce03483ee9fe3097c1424fa78c1a19324fdca351f4e27ea7f7c12302093fb62d0864c9fd706942c184f48a7314e43184fe982823a9a7f3c3891f993a8e0a08ea29fcb161c31d4fe387e610427f0c25f0be13f7e0fc82ca9fbb02341d14fdb8ed619943184fd98ad618c27ebc1f31d953f560ce82169fa70e2422e4fd18c16167432242f185e23f3e17b8e669f9b162404f83b49f971b443724fc98872185a7e3c59f0a093f1637987629f870c4c1a44fc18ada10ec1f98471064610441ce8fbf8db61bc27dec1db0a6927ee4fd849514293e1e7c38a1e9f770f2c1918e709f731d1430b8fb78e321d1a194c581065213ba7dac2a105053ec638185d69d433a8478dcf1b146d3a867d88ea09f6719943a44fb19dfa154c4fd84951dba28527d7c12502093eb609984549f57079c2974fa98a2218627d3c2db05ba0b4c4ae88dd13be3e960a08fa384be3e860f982ca9f3f079c2994f9d80ae1a940db4f9b847608f40fb81c29f3307e41624f978a223ac62b68eb09d2b0c8c21d83f31d291a4608186910cc53e5604180a89f27168477e4f918b42192a7c7c4e11f1b1044379871c9f1711d47c4c5710c613e1e24489fa9f0b079403a4f7f8b0a18ca7abc5530c893d4e68a816119f13cce0f2852e9e37127c4fd4f0181c60412770c4410c2d3b761fb845c9d630c8c2704ea1940e126c4fd4e9783ca14ca3b4c6610cc51d7621e86168eaf011c7bf4755805e3d4a3a6c62b1e651d2e0ef82b48e8b181478d47438c563b723a0c1e31d611cee3168e968e73189475043eb85de0faa39bc4d11ead1cbe0f187568e53049415747278b123b82390c6291e01138626784e081e700c407944f989a213e20ccc0330331065e0198196864b00d41924093805e024a047c02f011d02460178090812b00bc04a41038086040a053c041014d06e602281b8837701140dd41b7808a06da19fc047067d0d060238340867b011c19e4343808e0d0a27dc4d109f51bb63ae86ec8e2f1d7438b466f8ed219ba38cc7690e411ab63b486ac80231cbc008469d8e5e1a7233ec72f0cf91c4e39787268dcf1cbc37346c98e8a1b22345c7450d151b463a286d086231c4c18846f38e261bca36ec7130db9151e39c85468e171ce439b46f98e9a1d2a377c74d0ddd1ba63a687188d831b0437c46d58d821ba2363c6c10da91a9e38587288d4b1c2c352469f8e161a7a0f6c75503d919863aa86608d431d5435045d78e86175a33ac7410bad19be39d85d686231b1c18841ed8d4e07b202bc67500ad19b633780568cc719b402b40118cc600427c1c3230ada0e8c046821d0326139277bc58b09a2) (ReplayFast.packedGroup 6 0x46c61bb8450a35f161431d51ad8086044c3385007834e401c0d451ab80e601b42cd8254a353031c7ca51a78afa17228d2c5490aaa085a1d5c03d019a0eac03a801f0659462e066918a9d3b079474e51a38112021c2af51a184c200b28cfc571070211bc1ce4fe18c5a3f828cecfa11d7e466e09e81391de93f8e23b8fe2a3330dfc1ce519789b2135c2f585e3085a46561b5834aa327464c57f8495166d464e24d8491161908f631485a10c8a178c2af4235847a155411a44ed8afe13b2812d0250b0e178431d51919d9617d48c7c54f0c7545760cf8190a15b158c8564fb981863e52302c605087a3ee278ac57b03ca170478a83ae801745741de800aa31b19cc37b8444a3170eac05040eb897a0612074c0eb01d146261cc918580ee46128c3c06f00d606128c2c0ad0121083e107855e867b0ef419e5183806a0d74339518186da01d28bfc269056145f61c98090a2f7168c1f2517987260caa10fc0210151085610a854f043d1a560818695068145de09982b6a2eb0dd41975173818602a28b8c1a704fa06aa8b7c13322db0dec228516b86260da4195516981720e5c048400b8dca1b8c368867900160cf61ab833ca2cf039c083516581be041a8b1c1e11d69114e1bb84bd08a5002e0058090a2c3005400d8074a2bf004c00c8074a2bb0d5c1de83d2800f19e400350fb80d201b422a507b83ce14c27a7c37520f53d262be90fa8cff19fc7a484731e9d19fe2368f48810303341d380810141024e049867f2085456e06c827301e54566034807107da15ec1f35157830e45560228f9ca2a71a940dd51518056009c197807101f1453e01581aaa29b038c76f514b838a061c0cc51498af60eda7e1c3691f853a760698e9c980f17d42f981aa9803300427b8c06a28f108c6104c65860e0c24632514581063bd28a1c049047d448651182e31511312e8908c4b04ea300a5f6c0af17d945062d48c3ea27f161c89ec5dd0c7544ee02f805b08a944e6138811701e544de1158be8a26b04cc899c37708a92b9e26b913306462b9c571c50f15c544ce28b851106462b82898c0ed1de944be88e8c9906ba32aa896c275208544ae2df852aa25300ec01b821ca24f01e4047512589aa136c83a5123825a1152890c27104de2ffa82ac2b120aa0ada88fc0350066313288ec36506c2324a79dc1871e754116822863ea23702d405e8bcea23319c4336867b000f1a240035117806200d4602511584f64002889c13306da1152888c5c11f55443e603842317f1443603880730571429e2b190a6938726f428889c2a2170d5c336510985522562800c4d509b640025bed10916fa145c5c351098a2214545bf510789be30ea882c5e30bd6135c26c834b0865440e65f8cb70c2a321287ad101188643d46205101a20212dc25a8cb0a20332a42598ca6a1ff135426d81e103553e3e2b683231f1d43f664d840d196d43ee12985caa1f3135426c832ea1ef0a4460950f5896230fa5fbc03917ed427606683e695eb127c57a500183be06aa636cc47190a0c2c6364eb7849a171a5fbc0e100fe3bd2443c64f1e25140e1bc85c10a03034c1f644ed8be618ea273c13f027600b2215c58d0bf23baa13fc5f72001039602180e519f109f62c184ee81cb03940238d330856109c69e850304fa339413f8d2f06261eac2fb84e709da350213fc27d19ca011c699842b084e103469e427d8a06011c699842b084e34f407280451a36099413f827d0bee345c69487ab1a5e221c6a081db0a01221e30a84df110d1eae189832e8a07011c699842b084e34f41b48d2f081234fa215c0471a6610ac69e850300e20da40838d2f01be10346724503885634f40238d33008a346c75b8d410216039401480df19ca13b42fb832f081a34ba276c0e5008a346c84e8d290c2a1eac20682731a5e345c276832e8857011c699812708530db422840e5a1ea345409180451a36011c6998bf717ea039428180e7020903960228d1b008e34cc5fb8bf51fde00a401380e5038610a4039834c885310a421585f0a1eb011468d90f521ee413c69450f786160c0468f82251a5943d60eb81d91a3e0c2c6944ed383b2070a132c1211da507f613281fd058943ce27a81e109dd43c62c0832709e943be2c4821c8b6f16ec2db855ea1db0e2423044658bde1192862c323218943ae3018eeaa1d3193c86645cf8e8e186a2e6c5cf0a921732873c57b07ba17123a2c4d10e8943960918106a1c718c47d98616a1c313e430b8335087210b27dcc58f09a214547dc446588c60e3c23250df87ee10b286ec5830435436e28b8616a17315bc1558195217143661758eeaa1af42d430b50d58c2e3edc27c50d38c32434637c8734a19f183c2824ef98ad23be2866c5991df9432e8228eeaa1931c6c38050c78dba0e8a862c4e1073a1b7636e871c835f07840d750c386ea0cca860c2590cdd42fe18e839ca14f16342fc8517214e3baa7dac76f0eda1c6c37c84e30c32064c7da50a9848242a285ec5e7050542ae855876e8e6706942c182168e2f1c5c399504da09a1db285dc5172173138c85a8618a16f145c27050b58e2e1d22810c71b204142ce09890b181a20612857c26301ea0a12856c50f09c142ae38585aca153064c10b50018b064002853c7310b554296239863087730ee4233847312590ee6492846d126d039e07380e50be1))) (q (q (ReplayFast.packedGroup 6 0x2ec451b82a91e16097c8c885f5045646bc5758323244e0a14690814501c23774082815f1b2d0a660f182b6852b06bc1208d1d0a5a3a9c8c885f5045a08948d79227028204d409c8105231e2d1426791fd16f241745778a3b07ea0c8c1c08da31c2a116c14c82951f6147f62b492110a2e1b5c9074b4597422da456f8a2d07ea0e042ff82a908b61bfc37c91bd0c361434911843d0a0e183c5a2518f8ad24804906920b24213a9e1208d1d0ad23a9c16c89cd12c2265428b8eff0b1e138c3a74ea785b2270271bd1fb037e06bc0fc852d059617842f385ef04be099c31d80f9020a153439d814f097e38ae21891929a3b24fc4a3894b11c2158c28b8eff0e9e1c2c2d6858f122d1b5e2b1851707ea0c8c1c091fd09c106be7538135028204e409e918f035e46442fa91af0c7615849138d1d173a2dd457583f5064611ac1c08e2b08b6082c36b4d1d8486347471b8b7915de0c8c2358e2aa44f097c1988333005601c403981a9056e0a0a71bcd1d0486145c908920b1c6e430c7158323241f483c77f89f4a4232b3419190b70e361d3c77f8a1aa417145c235920f1dfe482a907c74f09c647b62c78ab69a3b090c5b48adf24020fd41c0845b0dfe1c1437c8669174228b42ff82a9237a186c710830d244610f47d78b451b1e47b40af82311a3948365bc846b15dd482e23589f4a4032da42358ade835f04d48c781af1e170b644e441af826a463c12182d9138227343d887b3135e145c77a92010b0a46bc2ec85e10c5a0ac41648e2303f214ac0d7859f1e1548064e08985064611ac71590c31c6d47fe24a8994a31f24fc4a3894b125e0fd48c785f5235e2424191846b070242dc8fed0c908b5463e8fe88cc9d4f463c8ff82d913921ec43d982431d4e26bc15882c91b7b36f422c8e20a3fb24fc26791fd129547fe49f879b0f3223344a584cf1d4e24bc8fec8e123fa17fc12c91f6a31f097c2fa918f059547f649f894712963bfc47051fb89da195a8ebc15501963de274fc58109de3a7c27850bfa17e13ba7dec315065528362fe843d0c350b2690489cd054628ea0dfc1bf0ca247ea0dfc2e1037e07cc16285e11fca47f20dfd20d23f60b848c881f905620b248ff9201241206fc29592232416396425f81451caa102c6ad41bf85c2464490091d71f3217848d781f90592099c2f785e704ae07f42cf8a0d027a48840df85050a16111c7de4a0da402482415882e1141a483c25f9211047603040aa9225825a03e2911c517242d475e8eb88a4a443013c1a3802ca43f01cc2284f2783623c9a90ecb9f0c0a2d0a90dc50f175948661e483b0a42314b49088450a42b079412a51d7a42a1e62726d1d708b932066408c7d0cdd366e6cd84251c99485e28a8b98835f167c0e08191035e141a90ac88d0f6246dc3e65213811201fc1da521180da3c826acce531ab2103472341bf8b3e142c2828433037e14d40388104941b0ba4506520f87e617f421e861b18f631dc82c520d89da47ea905c2fd1bc9482615582a912c1481e1fa845aa1e745ac277836f21e5418e831861696a32de4596848d16a1481611b8f19047d480e7638edf9dbe10da900c2e9147547fe1748a36a28701348a150f3a1e614cc27751fd85d228f28fdcf070cad3ede2fd858b0a2a13ec7db861880170e6400551f99df243448de51f78e9247d631183f50e7947ce8de861923e30aac4af4e9786ea3a5a8f7c2b7050d3a7e0d08e9ea1d70bac87550218a2e158c855842b04821dbc8108216a3db167c30785070a16079c1b78534a3d7383c1068cd0a17b176485e51e98afa479e8f18fd583e23f52271c71b0e16138c10385aca3cb15ac2714eff8a2e46f2131c5ef04c63bfc23151d5a3c607c4130819d032208940de908123aa11742ef9054a3c70e34273845f08c20ffc1fec38f00590e361fe838d08b947861c4809f0b120eda8dec5ff2379477e01d80650072018c15b8280a3bb415414151db83f2097c0e091d9833a06428ebc5eb0abd3aa61ef8ea8a3ab47542f7845ca3ab118422e85df07fa0a0c0ce84e6a3a742ac2fc8305239947462be91cf83e6085a8e6c517209b413421547218af21c842ec8632a15716342b1842b0a2e42aa8e5c1ef0afa157a8e4c51720d947061fb8fd2a0eb1624877907504351d0e31c854d0e85434e86985aca36f15bc28b906d216a40721f1c3e107c541b615285ff0c31156e2ad91c09fb715947ed400b8172002a049c1c50125047608e906c87f7013c1fd47378c5e1cda875c58d21d543c62bc90f087570dc41d5515b822e456a896c1c5225942860e590a09f5317ec7d444d386e61142188c4d30621459606591b689d3078427444538262114a090c12122c9410e0e29042a16f158c85b47458b261d1283cc0ad20f141060ee9040a38f049408447218b321c82072c04101c91eae1b487aaa38b0dcc87c4f818c163e027f5c5f71fd5470e1b58f749da30da47684ec580763b128e0c0e90112050a8dfc669053a058c1864fdb9fb643aa8d0c26323413cb61c58f2d02720b2a8dec2a90c310ea684683a904313cc61268f048e9b027c26a83890e9a0edc2af813b027e0c9c7985017849a405a878c64f0c7107d62fb81a50e4e43c40fa81f1005a098c07a8288a37745ac28251b986f6115279bc1e31e6d46de0ee821104a946d639e86af053546ce1b180bf0cc5) (ReplayFast.packedGroup 6 0x1c8c282905b1ab23484693858b1ef535665cb921d16392b7617281ef0496168432986510c5227cc2eb813f071a0cc456e8d591f0219342ec85e7240a3ab46bcd0552179356609d822b1ab2018c02d91d49ab30a640828d57097e05146aacd831aaa356256ec6290b4207bc4f9838d06620aa46bc87cb15b936f62c48555212243bc8948dbc810f162400c8087242643bc6dec1a31d51364668981771b09363e0f891d8927b194c32886290b4207bc5518a9f0fde1fb44f18d8f055217fc0fa87271522064c69343a983de0ea44f9455b927a06bc2ad43a98b1207bc26a8feb034a0ea22ebc62513e6175a6c7d1fb13e713542c18feb062a0dd22adc65113e6156c80f86511b16363616890ed125a125448a4d8b8e723b34906473985a224b409b87388ab727cc328855b21da363c53d455b8ca6194454f88f50486278c55182a90fde1fb48fd855b0bee29ec766846108be478c537854d07fe068421e810109e2042c6c6916f1b15363e328918e8ab7194455189e30552194c54f88f50486293c8fd846b09aa17dc6c886510ab618a46de816f01ce363a6decdbd1f5e05bc6c74d91949e11ac47a82431b7d27ce2d086530ca207bc7b991ed21921ccc8f88f7123f6175c5bb81371fb9175e4f98a35143204dc2eb49f384ba17fc4f98b7315d22e6c1fa813708d6301c2678fb093e7175c09b8acb1cbe2d9a49ec1af0ca227cc6c8901b127a470480f920d85a2365a905c1f71bcb07040c84d97a0b60b9449088df1bca10f4080825d1b2d24f6328893d24032ddc24a8b2a927b194c328893d23fb2dcc24a8b26927b406c6c889f305a207ee328892d07ea237c49685a10c52368c49e84d50bee16040fd860d20bb1244490501b9b2227cc32986512036407c1c6894505a2241e09f87970f2a241c46f8de509ce468472f81f7127a06840c881b103823edc4a1501b9b2227cc328901b203f0b444a4494585a2251280dcd9113e604d4328901b0e731ce416888de8e730fd4172862504ba0b442ff890708d6301c37f87051e8a1aec39c4d9193e6168432986510c522a8c3f687ef11ea2a7c121905d23fa04ec09f91e323820e2477a81f714de113c4f1855f087a040415485811b1a362c548901f0a2e36428fec6510b4218a453d89e323fa2a4426a85f70b0207ec2adc60d092229ba0fdc55b01d2157c0fd8142a3fb19445518653153e145c47a856909c73bfc3a784e30b1e297a82ec6511546194c54f87ef0fda27cc527905d027e478c1c691a103ee278c1548e5f152206840c881b103823edc54c505d8ca2417453d518f892a297a4f9c1350ca619440f78f030e6647ec31290c904763f742eb8ae917362dcc4fd846b180e133c1fa825d0bfe3ec22ebc5d715962d9c72f8a188baf0b9431283f513e611ac36b8c0714561c14381825d0bfe1aec2eb87398a8a1ce27eecbaf15da2e7c5bb918f08d60e0460383231fba28ea864c03b006e085211dc5a103de3dcc8f191d5033a08ec83b82149cbf0c8c77f90b5216d2b7651587c921920c8c8ea8e5f1f0214aa4f9cadd13e6368e267862504ba368a8fdcaa3153e293c548918f0a2e0c8c270871b0e9e3bfc4f151ed813e3c0c8f68150a3e311848f1819d21013f760c98701042a1b6c7ee51ed8982420a1bacfeb04fe0dd4195518f8ace158c56e50c98a2e28aa85dc029028541763288495122a0b4452f501b94f60b4449650118bee4042788c3231a413c2e0e08e2a9d7315ec75c4d979b2e186a0d7c1af0ca6195445988b11fd23a9e5bd8e9f892a2cba72ac46b147538de2ff901a9c57183c7ac4d818196028210ec149043915d62ba85469afb067410e41af9e0e06ba685cd0b02ee35f2687cd8102ee343a711c0e31f5d360e6ac840b081e3912688cd1102ee360a6bccaed055227ca6abcced1af135566aa84091aad35e66bc81771a0d33b60b1816719d9350e04f815499c7350c0bb8ce29c3f163c7884ceb82ce33aa70dc06b00d20ada51cce1b13960a8c51c4e1b855247c26f2c9490552237a6eec45f08c217bc2ae82ca9aa317dc74f4ba9975e2e6c2888ba4858f145c5d441bf85ea0b1a0d7c1af037e195a6a4c6af053928ee1918a3b180f0fd460341bf837e229c0f9858722523fa4594cb75092a2ca20dfd07f037d349e2b190ba980f0e0422d41bf8b0e07cc15882c909da18ec81285d90bbe17841658141027206fc07c814900e201bc096821d043614d41458c07045a141c015834b085a464a0dfc1f30b0e18ec2f082cb027205042ef85d9037e027c0aa84bf0302041471541bf83e6161c31d85e10596050481284ed227e3524116822b1d7e354469381bf1ab212fc0b38de29aa30904900920d0ac6145c6a884390c3a1d3c38d870b216e16b419191ec9aa335446ad8d57218610246aa4d51881e102c72a90c31c89352627681f30b0e18ec2f082cb02823dac70d84bb1aa20c246a48de31bbe103c2d48ddd218637926a8ce211aa24804906840f0a2e38748618e229c37386c1848d491bc6102c6f04e1b9c42387c2058d509c2b386c1848dda9b4717fc82c8efe9b2f0a7435687469a43158c28b8d1d216d1b5e23586d69a3b1c5c2d64b458cde1c520d7c1af0cad28ee86484e4946f3ebc08280f705090c5618a855e852b154c1d741bf862a0cc20d7c1bf23f606bc29682990482347471b8295173a)) (q (ReplayFast.packedGroup 6 0x1c1c0b1829d053e17540228d1d0ce10e0e1c184e515ba38f4014438389ca2b741c14d8b8c1610d21c1c0290aca11b431887590df60fd4786845b07060b7446944e595ba13946c5496f951609fc4b74d8b892a274a68ec031006a105a364c6e50d920c92272cf0d09ca1624014856508da18c43ac86fb07ea116c1be85a11a3a3afa640c5150bf6186256ec4e50052159423686310ebe1be41fa82a91dfe46f450685151b2e2b747868dbc95bb320409a81ef15ba362a640c1350bfe0aa42b2846d0c621d641fa8fa305623e8412b8c809b2f159431887590df6116c1be8d971b7a168431482f503f210d47c085e30c1a3b9c59f4d978b4218a46cb908d09ae13545454d978b423bbc68ec5e30869150e31489db062b13541ba8feb0b0616840f7831489cb00a42728d1d0a863c3481d45438aca11b431887590df60fd4043845b0706150a68ec4e51b2e347271ec2dd119d365e6cb8dbd85ba36f26dfc2e11f0219343068a689b7b12544724d97826a097c0df4d1d8aca11b431887590df60fd4043845b07063c1c51f454385ba23e2272c4e50a8634746c54d8f85b6253a6c5c2db092a259268ec13505ea0aca2a1c56508da18c43ac86fb0ebe0fd4043845b0a860e0c30f89e71c6e25e2272c56508da18c43ac86fb0ebe1be43b0871b0c5216840f789f309ca04d47d1893d1dfe125452b493d93a2301c4ed44e5810e3c1c5238eff13a106be52383cd14ad00a601484e5035e19545da4229871218ac2c4809f23c23f341ec8fd323c60e3419785ef03e2067c3a68219045206420d7c93d035e00a42728aa5059e2732639c3cd233127262b38d1d1d6124f60d7802909ca2a9449e907f05a2252a49ec0290cad13962728d8b0b0a06bc014893d18e641f44e44d8d813e420c7814d8b89ca00a432b83dd035e24f463982d1129a336604f9083049a3c0a36ec6dd19d913960d78029127a31cc2728cd91391139601481af127a31cc4e4802909ca2bc26c1c6ef082d139601481af127a31cc51e82d1129a195c12684e49af32eb4450874893930b3c4e443e18afa469c1f091e30656067c2794d598b2619aa676c46b2059336632a907f05a2251a272c1af005224f4639825d0bfe195c31282d1129a15f40f78733042e2e8c0c984cf064615b427287150cde0fd466c8b7a9393273c32a89c899b322cc45891e898e72a9c32a8aa08daf04dc36b49c58b1e2712603c323216d1b1e19783b0882b1b1c18e8414973704d42304ae98b0a41f2278ce89072e336220ac4f1050e143407784148ebb17f43ae4a9980e2278e0378534882b418c20a49c78ac6145c2d549c5879a16aa4dfc58f0a2e158c19183cd216e1c5e38b85aa92eb07bc781493d805206bc49e897511c20b444f2414d818205324bac9bf127a00a42d18657035e25d42f989c505a20b3c46649c591ee25dc8db8a92937f24f401485a30cae06bc2fa8974930714b414c4975a35e25d416884ed1212397c49f4975a35e294472f84ed152524f6014893d12ea260c1678960930724f44ba80292412168c32b81ef09da260c0c98727059e270472f8984930717fc69382cf138125d601485a320fe195a4a2c1370d771aec043493d835e00a44f285ff0552168c32b82f705d241fc4bb82b104b231cc6378e4109da2a4c8e4874f0e921c6c39e8405216d23d67f5827f1d2e0ea2451c09f0e4636f2450c4d10bf647d20fdc2611b1d00a60d7802911420b3c45081fb0ca20b6447a48a18ca207ec835455b81c203e20fdc65103f62a8c16789ca83f707ec167855b0ca619444e387ad0f5e09041728a391e8e257c2ff88a3135a478c450895f0bfe168430d91f3087a143428a899f138a1834382c1c10a0d1aee31286ff0e0a3d1435d89078a8a0b022adc6530ca20b3c0f785a11ee6271c3d6895f114626b48f1855b137e397c6d1898307e23f4a451c4951325175e1b9832a83f707ec120865112ea0aac3298a9f13c60ba412c85ff0bae22863a387530d5a46fa39cc49b14bd07ee32881ef0b421fbc3f686530c5207ec8f184db0ab63aec8fd455b8b06067c10b41fb8ca2228a043c46b180d00a632881af0ab600a4043901f1545021e3298651010e251454f40878ca6194404387390ca20b446c68d97238207ea39cc2d11b161ce41c68906810f14b414c82410fda1fbc47a89e305d20aa404385f70bae1d4c334830d215e041445088a3a31e29ea450d1e319da09840fb81a1044e06422ebc5a1237a143428a8a9909c7182c28382250c99021e4f185691522145c27140298ab619441258029115622a490085a123aa478c3268261033a17646bc4029835e156c49e802903de168432986510c522b742eb80871e4a228c45091d495bb162404f8727225205440a981a5033a130407a8fcd07620e1c1c5805f065d021e0f785a10c5227cc2eb8f2508be0fc48ef91d50f96368c4454029849624f432986510052228c45089fb0552021c3918b271d523f341c4849516e5021e45088a305ca07bc2d0862915d227cc2eb8b9b027e0e348f191d5064619348d08331033a176482a8e3c805307bc12585a1127a09043148add0b1200a41c48e4c8053027c0f7858922521c8c0438727033a06940c985a1005248147c08eac8e47060407b8d428053190404f8651010e050c014801b01c603847548d43076212fc18e87ab22ea) (ReplayFast.packedGroup 6 0x8a42cd85a50ca600a42be8f5f03de09341f08f730b923364286879b08ee15c431887610e363ac416d8fe9042e1e0c3e843e1871a16d41ee85bd0b860f2432987090f361fcc3fb8a6108ee15c41bf83e10c622a4c3b083230db60e72303c2dd11ee1e6430347d192ee1ec43d98fe88f37294440a88171fd11da630b840909c1169601482d30b491846377861f099e3ac41918f450c2210422d2c2290ca600a43e885a514fa3cc4381c2dd125d169638185a48e0b149413f45a58452194c2d247038fa208a401486530e063cc43824703805208a43298f61201e0b7479888e112961e6c316846d0af604d409c813d1dea166c0fc855f06fa1dec37f87030df21d8c8de8fd90a1a354449f433986721da23e8c2290ca61f4401482c90f720b6c38289cd12ee25844d789850afa07cc2ff83810ae218c43b0875f0eb21c6c36d86f90df63e0c50686190c36021c4e089a10a1a10e409a8fa10bc23b1c8b584ee8fa300a411486530f721f445528a7d14a227942b882a90bfe18c43b0875f0db61bbc37c91bd0c360d9c22182dd0a1a15c41fa87f10fea09a447b827f15260c8c28d8ced233e105c05c9118913f2b3444ec495156d1f4612f91df0c5a00a411486530f720b743e88acd102e24242cd81f90afa3e8c8ce89f3026a0df456f877b0fb73b5c7ec47d18052097c11486530f7215c431887610eb21c6c36d86fb1fbe0b748ef862d0f7204d409c813d010e21a44978ef50b3607e42be91cb13e60df47c18b688f7311dc2368acc84c7098c2ab85f084c70984131479f879213123c1c1a515250c9626f83248ef711b4903473784be0b2a383c32323311c1616d82dd1199181e3cd8fe88b4b125453043c7822e104a114c0290c5e08a432b43838c2e100c85b423b809a013c285422980520b4c11d8229153a227c44e8fe916e212545924229847600a41c1822905ba23c2114c3c70fca1f9c1148a4b08ee15c4318875f0df21f9c3f291e313be0aa42d291bd141a2a54286870514d50f1e1e38a768b4b169416d89708b4b0aa42d2875f0df246f47d4850d04fe2a322d2c7e50fce18c47ec8571151a07d452543c7892a296a1c1c23b00520e0c1e345438552283228ec2ab055225721e3c2f5078d10561558a0c878f40c416d82dd118d0e0e11d802905ea1c247eb82db135212544c7424788da15c431887590eca1bec3348383061908ee01482471e0e08ec1e382dd11e50f1e78384151f0214742a183c713c1150e1f984a114d908ee01482471e0e1cdc01482471e0e10543f587e923c608ec11281fb0a8508ee3f4823b0a870b6c4b9451d8fd61fa423b8229149910567838a79092a29721e3c5650c621d84392875f0c52187c54b858b0c0e3ff412c89730b4207bc47a8a8f0a1e3bdc7938ef087070574043429f85ea3f5a123c0290706091c15082ab05520a7c1e389d71c7a3f4c2f783f10bbe0e342c4838923c23f34383803d07b217f421e8229065e1e7c0d28414878f0a7c15482ab0a3a147c17a8fd712ad0a7e15482ab0aca0a7c2a183c70ec21d7c38d87250e161be43bd85a513ba1edc3da894f127a478c13081a124151dee14f82a913ad150e2b285430ec218c423b89d08a871c6c4e8894f180e150a279c71b180d0a7e2b2829f09e61d8436f877a8b4b162c28a85fb09f23be430b875d066a10e42d288d48ef70aa4385877b05ea3e04509477b8b16145477c88d6853f0a7c36fc2f50eb5169630690de853f1594154829f0ec21c2c39282ab0b4a0bd47eb8f81134d16960f985650b1614542fd84fb0b5a06c412085a105ea08da123c3830052091c78385a50baa470416e88e7093623922eac2dd11d1169678385a50dbe3f4c2f587070baa434450645d58aca0e2431485d513ba16748464707a3821f643eb82288dbf275c2d2c5a5141a320477f91bd0a1a162431482db12de16743058507009a1b7c1c491c121da0e3472687d703e2139a36fc7db12d207d453a45a58aca1d3c38d870b05b616947e985e51fda3f4c2f583890c52190c84645d58b1614542d583c91f9916963ee87db12d207d404f8a7514a6145c270858f0b560c7490c451d85ba147228fc14121d9091e01482471e0e38f44e8856508ee18c43b0871b180e150c6c7451d91ae1de43bd8fe889e71e0c31844e58b0613ca14fc63108ee27ac3dc87bb1fd1091e1c18f070bfe00a42b28247078e1d7c35886f9141a32048de861b0a1a10e414f82e11f0229a4250c5a11f4d0a7e16e88e911ce23bc30683f70b3a141c21881b101f60a7a1e3c63105ba11dc47142478bfe00a42b28dbd141a320477f91bd0a1a1f44318875f0d62091c5208a49148e18342ce8f810a0e09fc17081b11eba258a123cc81141a16846df85ff237a283477f8c810c36110c28f851d00521594318875f0d6214342d087650cd21bbc3b0870b0dbe1b6c25182db12de182c283850503620cd414d829f0baa347412384e50619091e25182470b4a16a438384a102ee0dfc1e347d188ee1f4452187d3148229248f187058c1a16743824dbd8aca1d24332863105b611dc3e88a430fa6258c8f181fb03623edc0e08a488f0711dc3c14d9782823b3256ec60d08691c260a08ddc89cb1c242d7853f0b1e0e8405a84e48e1302f41e684e48e0f1c243838add0ce51e0e16e87810f063fa447e4adda35a011414f44e58942)))) (q (q (ReplayFast.packedGroup 6 0x1fc65438a6507e61fc24c1c87315d2197c4b9898323821e0c2258a6513b210f41548101141e395a5bfc60d0c91260e4b98b8716fe0e244398edd130647847e6837121f2280e31485a11d75260e22582e518360fcc21e8cb50c0e23644c182431c69260e225852d130604247958a030456380c69e815f1b61306e16889189407112c7218e67055210f45014b8790e62ba432f4b7f90e62ba41698b8a949326dc71b8a20943f25ac71b89d893db0b6c4d149df8b0a3c7a4b9ca4905a618f443983151de627b2439cb7f0b3225cc50f89df0af618a431c887310ea2a1c0a081ff1e3a3ae25bfcb7f0b3225cc77e844b167210f415889711cad0f6e1ed832e96ff18942cc89731dfa112c4ef857b20fa2cec17283f3087a17f451082a904ba040414e86af0e7a31dc8e38c1a96730b3c4cc4ad18a1a3d6250fcad1143e277c4b9857b16722e1c31985d91e252b464ef8b7f19b212545684d49859e26da66cc9df16fe287c2bd907d170f124459d4b7f8af62d7483e893c96732d7478f8a7295a30b3c4c54a1f92e64332507d1c71b611fc63178a65087a1fc416e88ea93bf0b4c16e8f070eca23aa4b9c64f12e6277c4db8a0f059e147c5434a0f8c9e277c4f6c9ed16b9277e4b982dd05b61d94460441594ca10544b5497393be283c32789730eca24da4b9c9df0c9e147c4b94a0f8f060b743b28a0e93bf091c4ef82471e0e0b74507c2d311d5277e32789df126d27b624a8b1293bf193c783897385a22a1a123c2470ecb09344ba46bb899e0fd431185ff0552181c171825d087a19bc8da8b3b0e8e06c430691bd1f5214342838b8888b7097c0f9919d0e4e067479642478afa193c33f824716ba283c56085710c621d7c37c87610db61c6c8de850d04fe2d54580837f1f060b4c0f98a72848f116c21e864f0b32091a14fc3710665091e33f829f11fe0aa435d8a87148a1d9418482fd048d1aee2ff82e305a6097435d8ad28ecb0aa45438a4514ca15c430686310ec21d7c3b2871b0db61be433491bd0a1a09fc3268a7f05c20c8c809830d19da064c120808d0429116e327867f08b62d7456085710c621d7c37c88ef141d116e32783f508b61fc63f888ff94420b4c4ec47f191de1d24376866508220c747f587f105a6181c2678b828fe32a1c7ec8a7e88b7097c7d08973026a116c3a488ef144227b450e87db010d116e1fa86fd0cca021c22d853915a51d463a884b88a3b23fc46c8e5f126110163f88a44862b00a432f8315080a13b42c2907d0a3a110450f89a7059e277a4d3c585134d277e54689df14ee133c31183f50ea5287e4d4847b131d147628e8b5913662dfc50f862307ea133c2ff82590ea61b5c21e8747167246f47d4860d0a1a2e1c2ce850703620ba48da44058cbe13b42024a1388fe22fa3a9c75311dd1f4616888be880b197c2c2907d05621f44509844108fe10141678956880b161483e8405152b0b3c4d2440591de1d3c38d82a90a2e368c85b8405152a394a509cad114260fd449e4ad1859e2562509cda3059e26c23e8c65f0b0a284c23f863b0b0a41f42f087010fa225a44eb8a750bfe0b6469388e903262a5e0f78726952b39648dc837b13c5284e2c28a13134e29ca509c58520fa269c4f0c96b14fe27648e48259099e17fc8fb49a78c7625be2f087008ea71b5c3a3470185ea3e6236bc5ff21810c5601486d7062a278456846078c4a09742ff905911dd0c56303870108fe1d4c16888fd062a0b3c4bd47538c0e197c380847f158627ac22082d10bfe0aa447788fd1a4e1d4c2c381930cd207bc10b8241142525162ce85048e1b161c89f90148e032b041fa89ed05a2368c16788ff159e0c544be46d78052181c32f86d70e0211fc386485586e60cca386c5a108e211043148a1511de1d3c38d86db05a224a42c3913f03de157c1be8f8316c60c5416789a88e03181c32f8b590e020b444994701870211ac2c381ef026e0b3c04389b30e020c5438d86db20711b5e01486070e1a1b5c168847f0e1e249c46b82a910a91b5e38680290c0e1b5c16889248e1b00a438689448e1f11c42208c070a2e269c38d85d10e9e185a386c47f0e1a0c5442a82ab0552255a386c3d108e211044b7870f0e1a1c6c37c8c0711de28424a2c0290c0e1b5c5078e5f16aa0c5449ec2cf13451b5e014865f0c0e13b436b46bb826e0fd435d46d791ea1b5c50e48f587ea0b8c12e85ff12891b6609b80868c0f3c1c49e8f07149223d45248f070c0e197c54a89d7088217fc1548e5f0c3629d437c85f30afe1b6254ac47f14933c1c4aec95d14e513d601e803b09e9284e0bf82e90619278623f8ac693bb0bd481849d182fe375242ac65f0afe17cc238844110aa1b624e0c60d0859269e1918f8d180d0c56314831492e707cc3148fd70c8627ca4b8c2ab221125be0bf84b88db30f442b386d90e1a1cd425c83090b5e16cc29f850d217d257624a8a54929f05bc6a448558dde1be430e861b0a1a174442a84ee91e723cc49eca4508fe290a479c6070fea05fc47988f588fe29da479c44107a212e4387870d0e361be449e88ef8bfe402a3faca830fe3276472f8a7e8fa30aac154894e8f3744347d646078c0e11c42358a728c0f29142338a4284530bd4812402980520b4c11445a58af60e241da43e185ba23da114c0290452194c2d283e10c0d1e0e0a0900e87c3) (q (ReplayFast.packedGroup 6 0x173e36b85ce936315dc4d84a1f86f20f9a4f6c1ef0e65278622c82c08707145c1c149d98a2e435c85b457586fe15d24dcc4d70a5632fa4d9c517099e17e4310876f0eda1c6c37c83831e8926c629285c69317155410d49838aee13ba1fec38d07fa11724bec13f071e118a443c57d04351fd62688d588fe3155478145398dfa199429c877a8d7710c48898436829f053c0aa807f02850bc651182f08a3b2b4c58983cd171513a6560897c882b05047d042f189d2147453282f11512126452a42f18a3a1aec54382f1148a13a43f884150e9e1c6c3fa8a83180e260a3fac51d0d7643c454346bb85e2147452284e90fe223d47d984148a3b13a422587f1170e1fc459c44e98a3a1aec27489d9110e2a2417586210bfe1fc41788a4514aa1654775876d0df223bc2768a7f0fea133c66c8401143d221e27482f1148a183435d888709da1fd235dc7f109d21aea4c1c4ed14fd23d623b8f8889d313a447a8b590c4a1fc428e89830b0e0b3c4dc8959131617e412e859509da18e477589b10cba1db42678cd90df23d1420088ee9307260c274c60d0fe213a444388f5059e25644d98e5f13d913a628e8f930c1a1fc4178865f049a15f40f785a10436085c83b82391d5a063414589e109d225148d3836b213923fe32e863891eb1fc417882cf12f91fc63f8907f0a391fc628e88f51f4a1fc447f85ff05e22d545af8a87151211dc7c482eb0eb23a64775859514912d7e3f8898391fe0b8c32c82a905ee390c70d8eaf1be20c247138299024a058c6cf47f193061fc41698b3b07e610f416988ff0a3a23d41788607099e0e341ba8b8296b30b9c8904983955a23d428e860d1306197c32181ef049a3d7c7b991d496ab29141698ad296033b742a98efc92e315b44b84ac193660f344c54aad96fe3af477e4a4985a6295251dc49f15591fc61788a45150e11dc3f849838c92260c326451d8a3a288e38488f493e70fdc231493382820b2c439c55d08c5147649988eb0a3a18f443982d9129e25aa499c51d0c7a21cc16782d1129e230228ec87313e60bc428e8a4511d60b644b585f50c6e13b432787f48a3b0bc416882cf118217d4276863b0a3a15e449949f395120b3c4a789b893db13b44d849838b32197a4b8c2a106461ba437790131d62064c30a828101de106249bc29d01f610c247acb010347288c0d1893711ea25c44c18b5e93c3165c4f04983927a17844dc846b07ea13b45c282d9064615b449c8fa1026a021c51d86ff04ea360a4b8c93713e6068a47ac8f5126e253e2fa893d927a18da49bca2305e219fc5608983129e0ac44b88e5b062a24dc17d824d1c41253e178867f034627b431183f5056225c463e89371b7e07cc2ff82571f1226dc52482590dfe47d44a7808684af0fd4311875f0eb23d1437d82572056021a4f6c9ed16b92b06178867f1446068c56088f5172215c416e863112721d647d186fb026a021a560c1a304be1c045af4a2385e22b0424a8aac93e727cc39648f593ba068e47a8a73092e068a4d1c42b1eca301a47ac1a311ea125c4d149e18a4a46ec27749a3859e0b9c4d185f513c218d43198b550af2161c5ac8a231249278616789e1134533662b683230af2189c2cd824d0e1a2d160f7837d2102086c0c9808d218e404a511c243215527862fa863d127b19742bc863a91eb068c24b8dd48347068c5448b5f05e22b5447a8a22880b15b45a290128347068c4f98635080a17642fa893d14e6221c4f08a82927b17d449e4c1ba1860ccc1b885c4927b0bc449e82cf12fa23d44ac4405834627cc31a82f10c6615e460d84051505306e4f986330af2161c178863505a2147449949f38c9e0c520d1c1a31b7a2a220d1c1a311e7306c35dc96b05b62a1a0d1c1a310e618a417885a103de27cc47982d31c9a2d7435d8b82848f078c7fa41a390e60bc433f82470b3221cc3148cbd239609348408e3903460c141848e5b1fea3812507cd691d1e103473b487390e6418243bc2f71c810bc61788cd90f470e242c2863b0d87177c22e42f185e221dc361893703e6162489487a310ea3fa23d1c2db0f463fa2361c6c31ed20bc436182db141e268a6dfc95905b62882361c2f10d86260e4dc82db172121de17882b112e21b0c32c89831cb221da4c1c41b087a112c72b48778d86260c60d82f190ee0bc2568c3f5055217e431091f5236a1d240d88ad123790bc66df86c315d2196471e841b087a112c17889d905d63f3a71ecae91c7a396672c91c114c939668e082d3167538f63618dbf1306125c71e4e4d85a6288271ecae91bab0b4c5ae4dbf8d862a243618ae91b7b0b4c5c84d8f8ad23ba243bcd8f15ea1b0c43d88771fd22cf42488b5e95eb127457a4da38a2e42dc20486169b1f470466c4d4988da18c266cc6c318f731ec580c49f092e2c0263dcb5f092a2c5260dc2d31a91283e249898a926f283c4db82d9126d283e16d82dd118126662cd8f0e930729cc24b8a8892e7166c8e5487385a620ee16889368d87306c4398983141e26642258971056225cc41d83f3087a31ec63b8cd902821b0a6a8c6290b423c3a66cc96b0ea6276260dc8731306283c4cc844b12e62e1c60d913f14052e1e312897105620fcc21e85fd141a31dc3a486070e7a096c4ac4999889625c4158865f1cae10f44cc82db167520ee532883b107a3fa2507d1c112e5) (ReplayFast.packedGroup 6 0x12042128135193e43b48b58feb16391ae6425884923c50fc659a89ad125a0fcc35c873c846f0aa4171825d0bfe10041788f310e8e1ab414d81b1053a03ec11b81a307e218341fb8fd3086e10c41b6845500c601a4098812d1ef20fdc4be859903de0934054823887e308dc30682a905c609742ff840105e23cc43a386ad053a03ec3a7871b05a20b4c167847f08820dd40d189ad125a1ae430383f10d7610dc218836d08aa03dc1408193034a2d9c817876515951ae626784d116ce1c145b6440185de00a40d182370b3210043e886450bca1c44866837505c60aa412e845f026a228450683f30d71228616982cf207a212c42491d5133d1f4616882d3059e068c11b82ef005243341ba82a9135a24b459a83f3087a181c2678c83196a2d9c8b7827e88030fd40d1823705de00a486683750b3218a478985e308020b44169818120ba15062be897303de3d7c1268f730b8e172c5c3908086eb068c878823785c60aa415d837505e208dc32c82f71c3508de0d1857905520b8c12e85ff06ea0bc479887470d5a0a6c0d882d1059e0bbc15d907d119a0bdc11b437585de068c16782d305a20dd44e788b1116625342be854117362dea2a0c1a305c60aa417785ff04ba18941fa85411746133c8fa91b50c0e1d240d8843d237a3ea45a9850d1c562eb22a0c27f0a1a14946bc91bc86eb00a43e841a38bfe09740d183750a820bc432f8f310e8e0b4c31282bb1d563f445d28aad09a240d45a54541857609740d1837505de00a416782d305a222847e882e3055217fc55685410e8e1ab414e829b0362040474b884b133e21240fd91e291430b4c177802906ea068c46188a116163f445b686051f262cd2450c2d30552097445082ef00520dd40d18fd1092a2c82461c2d3034647f2418c5671c3d0dd641881a305de0b4c5d98b2f05a2253416789cf116622c41c691e303e206743938af106ea26fc5d1483183460bbc41882d316f520c60d182ef05a63a7a200c2e304ba131c21c88ef0c0e1d242a28cbb0d6e27820d1c2cf05a2068c77986350c7218dc2c385f51176231c45c89bf1185068e0d182f109da0bbc1548f3110620b443a484410bfe0974312840108360fcc225873d099e31dc65782b108e21e8c83f89008803068c17882ef05520b8c7988831059e0b44200825d0bfe1d1c356829b03620a7407d84ed08821e8c1f28907089623ec83f82b11336261c1e78e4e91f7242c48e891b137e23ea483c38d07ee18342508431086e190c1b6834b08aa278c2834831859e0b4418a84008a7b163c1e789c68803197449e84010c71068e0d182ef00521d0c29e47d1859e0b4431c86370803161c2fa88cc83470aa4177845708fe068c01484008d7310f43a486070d6e241a2a0c2a9141a46f45a58515168d14f631c86370b0e17d416787d088033bcc31c86370b0e17d41588e5b08d60b3c16888b885df2d0c29e8a890a7a0bbc2ff84011dd6165412e82cf1c420b44276907f136514f6169854105de17fc2008eeb0b2a14f431f842b04ba2c2c79a8b21164e183c568454185a60b3c20082ef0bfe3bac2ca854108561ae42a68b27132620c41688914906320c44198b9b849a479a5a1c48b05e11ae65cd86b8918b09348d344018eda1ac4177825d0bfe0aa414d81b105a210045a186f9059e46f428684ed191a17642fa88c318de14447ac88c4991b2d0c3b686f91e620bc4276876b05a2100417785ff04ba0aec8d786370caa35a464684cf1dfe47d44944c8d8c7a240449391f508d60bdc6464d6996861db437c8f3105e218ec2a686370caa13b41548a0d05a210041778edd1236474c48e4c6f918e3bfc4614a898af2195431c487787ee2a2431d4401968641fc3b682ef04ba17fc15486f911de0ac431e8625057621dc17b8c6f08023d1243bc2bb10ed2d0e16984971e4e1db435882ef0bfe097415482d1053a0a6c72c81b105de18f42ff825d05760bdc74b8237168635a272cc63d05760bbc72c86570d6209742ff82a9053606c414e82f7046e3a5a72cc2f71cb13c9e3b686f90d620bbc2ff825d1e8e0aa4168829b125a06c416791bd135a143413f8b671dfe3ea47938b729e8f0fdc3b686b105de18f42ff825d057625f422e82f70aba154c90281b105520a6a75bc57d0b363ada798c44111dd386e0bf8e431be2386c7574f279c562db278fc5950ae93c3e2a983b69e1b17d431b4ee984ea106239fc1b11b7a247235cc2ef04ba189416083eb08ba1ae429e873e9dcf0f3c1e88aae9d8f0f444bc49b3922226cc48742958af60f741bd8373052a439a74bc1011241396615882a91c853936154829c846f07bc2cd824d046d39062cd82389c7b11041784e2188563bac2ca898e9b7f15342a985c69b7b183c2cf8506968726cc215904d0eda143437c8a0d124209fc5a14d83898e46c42644d69893a2d2a6acc27b02a933662d685ab2366185a5c3c1e107c52e16070922497070f74264479f8c2e16ac21c879e96ff301c85a91c896bf07cc86e4b598c1e10c25aac2a5204d0e0e37c84cf07052ce6077828087070e0c7a24ac18b3e433a544c5d908611b0e36186329493165c30785250a09276600d8a489363165c4d847f1864627623a6c7f10e9929fe2b286309493016c07c4a23899e3fe47ec48a191421d2464044ef89de45ac7e349b3936610aa073c0e70215))) (q (q (ReplayFast.packedGroup 6 0x17d42ec85a107be19124b7c0d307d122262448ab2882b17d45da8889154a10545bc898715de25bc65d49878bea2ed44448aa5082a2de423f8b8f115e22b449382dd129525be09a900e882b222455285df1d46095c57783230bea2ed423b8bb10ac623d43b086db082922262fa82d3176910566398b2c84af17dc12b88851112321c2f0896f05ba24ec7d18415026a2d9465d8adb124e11fc5c0496f84ae321c2fb82d3151d0f7e014865e87b3166c4a241db9fce478439183d907be00f43d5832f003e228c03a850b03b61412493c5891731095e4b78c8704ae17dc2f085dd0bb2167c11d898703f22a3447a91df05963fa409e813918de125c16e892698df167c8ed8497005a2b0c1c38eee951b25bc24b896f130e1d6474c81f90bf22a342ca8eeb05c23b2a546c5f70f062c0a4c3c96f0bf217dc65a8595130e1d6474c82ed1dd5261e4b78c870bee32d424982570b3e177c2ee88f505ba31f44c38fd3151925be12b8c6f12de0dbe17880291fa107861b781e10a6934862b290a492df25bc2fb8d210912295a690c1a30bee327a65aca57034627e24b7c96f18df17dc637888f111a32d265dc0871dae23d265acfe916d22c7e24a8b1e9733228c22d4adf834629d2546c1a3142124ce2f085df12652a2e7d988f48c8f027c2c487048a7315ec4cc425784ae2a2c2fb8539206231ba29cca8b151a0bc42ec84d18b4200a4323425795162a341788c870bee176412b8c6f0052192212bc2f5145a2e6426882a90bfe00a40fc87830e6e2da409a846d0a721d248de8c810a1a2e742cd90e704ae2b7a545cc870bee2a2c1708cb50f06125c5b08a110c7e0b74154876d0ed6249c37c8665190223d45b18765158532d61708c870bee177c65d863f0ed6199447a8cb5148e125c7e98a7499770b4c52c4a8b85da32d424b8c870bee177c8188a8b14ea18fc3b5866511ea3f4c5234cb585a6321a546ca8d196a321c2398441191a17dc2458cba930f29d44c388ec99772e745168f310e92199447a82dd15be1d9449f4cb58bee122c5cc4a8d8bee17645468435144a068c52c4a8d888217ec2fb8a8d0ebe1be430d82a9193f12244fc4a8d990e11cc2208c8d0bee321c16988f50bc21c0463e8a8d05ba1d944764c8d8bf6159428a90e2951b2a340d18a26990f17dc2fa8b9f190e0bc42448b1c990f17dc2fa8a2b0bea17dc5cf8c87174600a42ec81a30e562a42643c5f70bea127c58e4a818ede1db438d86f915012e1e2b18517170d31f652381a313dd31be51681a315252e6e2d18656970f16b4690873508121be486d4b7f8c7a00a25a3c5150a1e2e7a54dc20507452a062fc8da294d30db41a64a5994b2127c2448a811536126c5344a9b953600a47c94b438afa3cf2568c0cf04a92836041814293c70aac30c4831848620c24dcc5790c65267e30190d8926f071479d49239be6380c2068d4a8ea70c0c72146ff81960952376c57b0b92171c1ee86588dbb3ac419186dc8d5f00a417846ab9246470449742778dda26cc15882a9034617fc6438c83133e096416d82d9154e22c4459894d03e63fa45bd83f523ea38dc3a986d70d5e1bfc21c843d0d562d4c49b8af10e4e396c0c9840b04ed24de04381351f420acc2f385ef05c224da4d9c0290cb1267e37689cf0f661ec40d1897705620aa44cf82f100523fa44d7846d1cb5095e12b88f4933f068c4bb87b30f623fa44d989ae8ddb0ac415481a3133e1bb44bb87b10f663fa44d7846b1372271e23f82f0937300a472d46ed9372267c1788f310e921d3c38d81a309da1bb42388441138e2a4c446888f1fd211fc5b449c786463ba481749b9933e0ac401486350552068c4dc86390a9e15e41f88aa116fe2a4a4dcc02913721f444dec2d9125d26e62358e5a933f0ac44dc89bd05e200a44cf87d105b224224dec1a3137a294440a88171fd22b3423d8ab6937b3cc43a484a304b20aa42ff85850c7219744e3846705b226f24f0cea314c1271e25185850c72197463e82d923ea26f63d18765125d26e60d18977130a1ec43d98fe9133e26bc17889b388f626524cfc0291de51aee2bd86ba8e6707bc1268732933713544dc49998c5a2662192c3610649261e3158eba928b18ac75c470d8c4e1c3248dc56f20391c8632787208e770dec7cf46c38ca21b0a1f8c141059617841f8873a921718b477d49078066455a480c50d0a2214145d648fb80d614d2361c8fb0c661b0c2ec8f5691f715242a688c38c8a179422e43a98b3609341d448a188da11dc563484986ee0f9a3e8c5870c711d3630589448e0b0f741da83b121220e1c8ba90e68d770f742e5429587ba2e0c26182951e8119263228ebd0c910b8e03882e28d73145428889bc8d6f194431a457f9f7e0e8a14ec29d1fb113d62bf84f488030c8c20046ada19218ac3a64607881235822a2c06907cd0a76288829c88030f2c8cc43f18a9a18ea1bac47115e10b0628b90db21a20b02171c06907d10b062c783cf0b550a767d98ee0846f194c86641a3846e1514312825d0bfe068c1ba840105e211fc7988749059e0b4c16883f108960aa417187470d5a0a6c0d8829d08820b0411b825d0bfe0dd420082f11e620b4c16882e305521d1c3568e9705391516200844b05e20b4c167844106ea0aa4158899f18ee0fcc30342c18d6e18940fd86b907e61cf426785450582) (ReplayFast.packedGroup 6 0x1c6c3a7875d16a615742ba8edd16f50f66758871b0e9e11042388ee10ba23e3a1a2ca8d068a15742aa857b01ba0e740df82570bea0f645bd88690ad6165c27086e90e361d7c3a790a50eba0bc44d98b3707ba22741da86bb013a3c5422481811701165e1ce8345037e0c742cb877105e1165e2ae857b07ba0eba1ecc3450aba15ec06e81bf04ae271c1ee85751ad20f622bac39d0bea3a7a1ecc56b20ae10021a2c57b01ba0e740df82570bc2177c2ee85db0bb20f642ba8345161a10043b0875f0eb21c9437c86fb0eba2bfc300877b06fa14fc2af85970ff217ec8704601826a04dc1658a60868b17d412b81bf073a03741ec83450aea17dc24a89b30c8e1c0a2bac5f5073a0f64753434585e215d41a243d98bba0f622bace3d05e215ac85284730ec21d7c38d86ef0df24794770861d032617441508b390825146e3008eb089730b4c5284221954e100453e4205924e1c0a06ec39d04d2095c0df82210e0e12e4411842d08de15ac30f851b0a32133c1fa832311ea32ec3b0875f0e361b6c377902f0c22467c67684170822347406e80b900f204643b180f30d1a19f441a808f078208142ba48238a36144428c826915ca226444b876386460fd4235856b11ea32ec3b0875f0e361b6c3778611233e33b420b841101ba02e408c8f7c8e0f095c0df8511073a1d8c591822104ae06fc288839d09721d8c3838ae48ec71d8c11084b9085a0e743838b0c8ec724cc11084b9085a0e740df870714c2199e0d18a008973095c110856b037e1444286839d0bea2a344118901128a2dbc2cb889d05e211cc85287630cce196425c49459202166c0df850d10462404110846d04ae10043b18667128a12e62bd90e70b8a0bc471e83c9097125161ce85f51365240612b81bf0a2e0e744804823904606fc0bf82f09047095c0df8517073a208c480ca8d1651208e411850d073a165c44ec02921cd208e5468257037e14441ce87f996de125459142218bea208c32c81bf073a17d441182f104420d165bd847b165d08861ce85f5165e06fc1ce85f510460bc42fb85d904ae1fe43d58517176614342888bad1eb2165c44e8345044217142bd8fbb15e108860df839d0bea38f412b85f70bba08842e3857d0af645644a68ec515e2427422a832319a638a41048e108443034c1f38221128922761ce85f509022d4a414c49516f5208e2ec85f504ae06fc1ce8511175a1fe428b8bb30b2e17dc3d580290a1a439c57885df1e5211ac5bd887310332a9c0d18a3c8ff3144428b8bb3175a165c48047078bee095c2b584771fb21d8436d870707260c8c1ce85f5136639dc3d5833106663a14012806d077e02a469f477188fe1224586442d873a0dbc0df842d14a2068c4fa436f873a06fc1b781bf085a122451f81a313cd1bb643987b8885b403c6c5839d085a362c1ce889c885b05045664419805219121cec2ed07390e8e4398a3e873b0e8c1ce86ed0bbe3f4c24f849d155210b455843a3873a2a0437685df1fa6127c2f085d90b3e08ec3fc887323c628fc0fb8de5033a0b5c47c439d837e17e45408257064611dc47a875f0dde1be420c87610e3640bc758851b0a3214347cb86db180e15ac37685df0916127c24e8b4500660e8c1ce80b91eaa00fc41187711052206478591e28833110c30d811708312d161be845c950306fc540849f0bea297c17789fe950324cc37649f1864617e42c68517216e3c4438a871b1d321d3c77582ff0c31228670d89f0885b06fc12b85110bf2177c2ec842c8ddb127c24b85f516161bb424f849705ba2432376c1bf09160bc424f849711421bb48ef858d1502207c4934a81893e125c12b8b07155611dc5a248a1837e127c24b885993ee0bbc52946ed840206fc12b856b09160bc424f84970bf218f42fa85df1fae0b84775876f0eda1dac38d86f90cca23d47ec8a810ed21434376885911411bb62cd824d0dda2aaa70dc32311ea3f147f14da38a2243526bcc2eb208a46f25c3c56b0bf2163428b8d791fb22e1c17d91d29af316342fc87610ebe1d6438586f91d3216b430c82ff0855301e60386019e7e23d2216c6010c7e0cd43b6842d0df23f220e7c51b039e47926b4c31d075d358638d8eb090b321cc42c4d4b8ed23f6242cc85910b6249c4944873828221cc39b4cb58bbe17642164b45864615b42be85dd0bb625cc1268b44965715ac8524a9b89122cb23edc6db06fe2a6c78f440188da3f620dfc401092e06fa200c7db080206fa3edc1bf0fb61e0c552c49f14b906fe3ed81bf115a22bc5528b2b1fd22de2595c1bf092a2cb220ac4970803127c58441bf8fb6100452e8415161205042f081be880332d42008f071509100620a8257165615ac2398fd90ec21b6c2008f0714f22a3452644158fb6105465a85d908f610d454247db85a62caa20acb2b196a11b420a82571a961f6c09b85dd0bb61dec23f837d12e60b5c49a4d4b9e0e297265ac4150bb2321e3298f1297030f742654b2b882a17d45c08bb50bb23c4c3298b8d09122caa637c06d2115105e1fa832308d6105a5ccc0d7021e40ca5c7c5df0bb23b7c2164415882a2e3c5cc8b08882b177c7e98b99190e10546378ab305da11dc2c68fdb13f9321e20a8b818bea2e0263ec43b169d31ce1698a8498df2c945ccc49f08292e3e24b84149703127c5954a8d8bbe3f4a20ac415130f)) (q (ReplayFast.packedGroup 6 0x23d22bac7d5219a126c3ec45418c1a0fdc221450b894644ea226c05f00b61132283c59d0c1608ea27dc05b00be114227cc15f1bea0efc6fd44e1877e33d2268c03b22c510d630182eb1eb90e7621a8d970739110e025804f086d0e761ce84350886127424f8af88973179c90144438282229445381ff0e6e27ec13b83a2886b0e74550842d893e296a1cec39d085a2a0c2448a5a885b0e7431e8a5b093629ac209c02916010e7617a875b073a29ac24d8a5a873b183452d839d09122a0a201c0df20051006027918087472c9424483a2877719743e843a3877610045a4829d074612445b8440188022a7456e8bb088032ec420082d3175d100614e83a316e20aec3288aad09222d221ecc2b11c850f1e2c381f3206e18ea1d1c3a317620eee24f8b24874718f40148b251602126c5a4439d8c7a13421c1c36b06990a7614e839c84c7000c31583f70c1a098c4f9429d853a26d483f838312690a7614e82cf1509026604c83b6873b2e3414e8c72870b135c26a853087070a741688a8486df23d479f902e868b15e480c433582ba3712190c1d920a90c7e0018289050a077c7fa429d90e221bc7f48b5b092a2c4212bc07f005908862d1865c840b000c01d8039050d080e7a68f4a837f000c032803b0072018c8f741899d8a037628581e10a0d000e06e84910406081454681bf01ba10f42fe82570bea000c1108e1b15620a7417882d3031108865908ab50a22435c7cb4003837e037421e85fd0006095c2fa85d906de1fc470d8b27190e08820c4c1bf01ba10f42fe800304ae17d42ec8c87063e1fc470d8188863f177c1d14205837e03741028221890a0bc2102c2030bea2c2c0df80dd087a095c1018e1b103a207c55582dd05a624344938a528407126c06e4189974a062459341979a5236740af8de681bb000c06e85d91e2603740cb8003037e17641018a070e56068c5354203800617643958aac81bb0e74014825701ba06fc1788b2b0ebe1be400185d9086a3cc40df82f105a612244e941eb891227da06ec39d037e17d401482f101ba07ac24489fe83d706fc17885f50346076e2448a5e839b073450541cf946a068c54f41cd834629ba0cbc5a300060e744c3418b808a24da0c4c5fd0676164c6d140dd9e0e000a02bc57d202d000e1ce80030bea3a9c54682570bea07ac1ce8003176606fc57889bf165d000e12b8003080206fc2b590a505e23f641ce85f500ae1ee4434886505a60814110405784ae037428d80031fb20e742ef80570dda12e202bc5df04ae000c0df856b214a0bc40f580dd0a36100402b839d0bee17648e082dd05a6278475188f714e2076c3028a5880af0e742ef8aeb16ea3a8c1698aa0800707ac06e81bf0ebe1be43ae8335068a06fc00185ff00ae163c1ce8a0080af0cd412b856b01ba1d8438d81bf0ebe1be43ae91e50e161d6430f839d099e16b42d582410792015c23681890cd6080c6c686aa8313095c2b587610e1603742d583c90e36138418e833500ae06fc3af86f908da1d741ce837d075e162477c86aa80af06fc3b0870b01ba095c2b5818b0b5a16ac05f871b23ca073400185d1066a138419080330ebe1be43ae87590dde187c1ce84cf04d20c7c0e780570d3e06241dd866a831307341018189032d073e42691c109f1062e0df80030ba20cd406e875f0df21d7437787610e161c6c1ce825704d2073c18f88350ad616b42d580bf23ca073427083210066146c33886e507a611040c5431f88860f1c30e41cf873a11b457f839d23822c320c5c56b0b5a16ac05f91e5039a138419080330a36460c33880570d1a1b9434f83d31df211cc0cb8413001a03ca001c33504ae15ac06e87610e36138418f832123ca00cc0df875f0df21c2c3ac851b0c3e0e7426782690ed2185c30c8ee10886100c0e78a2303160f641c18ef10b5602fc001842d0c2e110c3ae861f09f60e148e0884c800747940c581cf0066000c02b869f1df2065a27dc6170886187c1c284f9892a219a1c2c5ab017e00cc66c80570cc21a7c1c28197040619aa216c3d3106a3ce21c1c75f0df203740df91bd07050f660df875f0df2037419a875d03d60d121c1c1eb01ba06fc3af86f9066a1d741ce83450b1e28021a2c39d169a4704594433584ae15ac06e87610e36138419091e50ebe1be438587250a36187c0f5839d037e2bac2168ae50bf6162c77b8fa90c2e0e0c2d685ab051a071422180bf120d07ae06e825707b2146c12b83d90ad60d1406e839d037e10b457285fb03d61c543a387591a950a762fd8473053907ae38c81bf073a0d142168ae50bf6150412b83d90ad603742ef8575157e07ac7ec875f0df2185c21c8cb5066a13e42c98ab683d71c6440b88150c3e1bb48f18edd14a22adc1be85930fea13ec0f581b103f624222bac745156d15061ec834501ba0e7412b87b91fb21d8438d8eb1113d0f661a280dd073a095c2fa85e115e23ac438a86fb0aea0f645bd80870db204d41658aa687b3177c43983450bea0e740df80dd04ae2bc4758871b0e9e1d745a985410b360f622a0c5f70f56215465a43d9837e095c06e839d0bea0d145788eb10e361d3c3ae8b531dba06fc12b80dd073a17d41a28af107b20bc401483230a8213246f98f7702ce34ba2a0c39d0bea2a9c2ee85db03020b442a0894c8aeb17d41ce81bf04ae03741a28af11d62) (ReplayFast.packedGroup 6 0x1a6437286a10402225c0dc82050ade326427b850f19220d341b5836d1926325425b811d136a46341eb83f30052102c3ed8674869b135c26c834d0fd6106c64a84ad2319035626a84d706a603542978c9881ab0d4c1b3835b0fd63242000c2a1055a0a9c1488c17180a31341398187022e445c0e481b1008a033c46680150036035409181850d2e03cc343868d0d421a740dc8897051e00043398e9d0a263262156c5ed0bba0a1489242a7980a045c88b81c903620114626818704e606dc35186a10d321acc44b82ad051e16fc331851919310006067828f054e000234bc5bf19321854347cc95097e326a2dfc4d509ae44ac64d40019926072402282ad0d661ad435081b70002061c3398c4d225e0d5c01d81dd1d6a3242153c0cf0392011414882a7119a305c00a801b01aa037c602911701e61a3433983531f0a44ba147c1c900aa01442df8c4d030e0c14633881d0d2e30ec35087b1036e305c14782a9119a048c64480df01c63cac6028c270946042420d915b0d1e1b042228c95045612f45f480b319251a5e34b85bf189a208c5f480b31926229c45848cd85223fbc60b48b1903a30ec0558c9b0982170c84748a7840209bc821482384560be4644481d860202bc89b8c888b7f16fc1828c668b7f0a842f684d509b61774820912517960a1418380b91876326c649812909823caa060c5570a960ebc060452f83ca16fc29747cf87f632423d9c20d20851ec60e48291036d1e6605780bb17c51c96288850f07450f861f0815702b22f62045c08b05d21c92102c5bf0409022e04587258f9a1f3c2a585dd0c7628f4169876913c91c6626b84db03ae070a383c9e7186d184613b89cc87c3304c0b58bdc810700e426d84d90106038401642058e4a4852045c70709aa022c102801b00b63d9c3d980f9189508160458205227e0f843d888cd05a21da44bb43e185b20b3c3cc876911ed081610288b1139e0b3c3b48aa6840b0b6c40e408b89ae177438385ed05063ab42a8855909aa136c045805f00ba01240d48239227e093479988a70cae1c62045c7070bda177414282050ab2152c4f082cb13ee18bc1f0882300ae086c857808b0456184464749f78bda15644f082cb09ae177438382831d5a15444fb8aa7227e1bb47a149f793c217742a582d10c761c1c2f682050bba42bc77a84d705063ab414285590a96253404b808b043608ac2018c7118b20a4460a49e7a1ee30ca4f0c7070bda08142ee828501c23bd426b82831d5a020c2a88559233626fe17b823e93733004607498789aa13645748330926b24d464e4945926630f2383c707213643e249accab09ee3172499cc3309ee3112483c393066124064808c0b081e32c2480c40d0812303244dcc950816325a1b3c36106ce325244bcc4d2296316a40ac4d709b63b4a3bdcc9109be313a383c707112e15442a5877b1136205240ec7b105ba0b4c40e48a598a610345ff489b91361d1432c489b8e0e226c32a89b291371dec38388970aa2152c40ac5c7053204ac40a477b8e0e225c2a8854b0266226c3bd81330aa2152c25d82990b91226e09982b700e611523bdc2990b8d1d6e25d84548e0f136c26a870703be06a489f88970eb6195c65f475b89b6135438381df035244fc01d84d7114a1d6c169877b0a1e226c3b48a588eb7135426b875a914b135426b8ba7173a14441d147078a96177431d86570e0d227e65f8c9b09be315a44ec76318891c1e44b84d5197e326c62b84df0e0e2e723b4c5590bda1da244cc4d509ae0de4888489789ae079c26a90490a61223e1bd91b900de0e12446c37b10e121ce2a8854b0b8e172c636860b83ce182a438c1e50709219e2a585dd0c651bb626a84db0dd921965e583991925081e1038c34909b0b3c553483585b60b4c4bb4823806e15642f68bf705960f8404b80f51de920762a885570bda152c4bb87b3233a23321f0c2d307c1198633090f8902b43f460847f9977e30d41048c308fef0dec1c247f598d631541048bd28fe312f485947eb89ae1364213834c8fbb312426f8c5a8f730dc487c477b89aa223c44685510aae17b42a582d3233a2a4a3b4d19b05951d8e8838c308eb7486c5d140998aae152c04c44e789b6136427347458a9644f239bcc57190a09cc608472589aa135c036806b0a5d139e2738f1c8e33135c65f87070a2e143c5d5470789aa135c90b8ba08ddf319461b830518691bb60ee81a88d5731148a08c348ccb315426f8c968cc3155c26a854b09b20dc430fc3b50661185e07191448c2300a432d460b86f20e12300c54f0aaa171a2fdc37707c611522fbc2f1053917d670284af1d19176e7028e8f096e3a322e8c4b509663a2a2d5ce3d0c351676472849f0052126c24a849f11ce23a458088f68b2717642ef84428a1726e41f443df80b6017c22887eb07be142c3ef804f00961f542c9859d0fee1f741fb8edd086e15342ec860f0c6629643db86550fce14546bc459d8b26124c3fb45938fd6013c024805d00be1944283823714b214cc3f385151a820f1474343df8a161f7c21c87ef07be1f5427d91c10fd61f7423684930fee141c11b8a59191a1f9a1efc3df0b261fda2bacd3f1b66057c70243df8aea1f9c3e9805900be18f43ea83e9079a0f7c02780490b2f34e41e28e7e8aeb142c3ef85930fee194c2ba4593893e1f522c7c76b0cca))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc336867922fa0cc2139cc2300f230cc8e28c410226304c139839304ca09a425bc20d01250a5e14b8401845630e21fdd1c518862ff42058c40870730dc622861507f5047e6228383186e074c3dc8c3f06ca135426d84d9238a310408f861507f641043768bbf04020cc43d580b9072630f4023875487f715442a586ab0b920e8a1c1c7b909aa136c0ef81a90aae3f34139428d80ee0a3400043598aa213542a584d70a5621c42e5428d97ea095e83b866080ef000426b80771da243e41b8820480ef000426a807704ae1eac61e425780021ee40008257051a051c0b88c28854f19f48c24077800201dc15387b906b20d9e0a5828c86b31ee460491c5194e102c654434d82460612053c4d509ae029a153c7b9187d029e2e08f3280ef01dc6218077014e0002149ccb10846307a053c3c9014e0a32147cc6f21f1029e2ab85590bda135426d85dd028e1d140a582cb181a09cc7e6907309aa136c0d6829318a901de1e483570002029c03b828d028e052c5fd828f21f10a4e13a896513260b5c45d428f86e6102c616428d8aae13542a584d90c3d01de611828d01660f242ab84d50a9613641da8bbf065a01dc1cc809106e61a0462086d509620f4a146c00702ee304a053c0a708e6029c25885eb0aae04d423184d509b60a345818b0b227e261c4868989035a06548e28c52851b119c053427389aa136419840a789aa13644838357016601ec1e986e10d06029a12bc4d50f550926124841f08423062124cca1084a307210fc1232051001e02580e3000d08161e183c5193900261b687ea8003002461d800102ba309a000c00918760004602808302ce2fa2004cc97000230142ab85eb0ab217b42a5814b028a118c1db8c270e8a0b2c0048865038f036422c82d3148503665658137149d002600480d88373178c2f5804b009e10ca06ac5570a96177406a41b796ae2e242338b6c824b049414e40d5829603520b6c0492009049626a84d716f903be06f8ef481d716f429540d98a96177431d85570a9603641db8c970bd6117433f40d9992e036461384590aae17ac22e8001180a15642f6854b0bba052c61d82cb0c7612a46ea8a7281b3000460280d902922f2a06cc5570bd6117464b854b0bba023406ac3b70c7619fa041c0490105030626b84d90705003e71e8444800f136c26c803704ad00060038c75001e000438c8c5a801f319c003830518e9001e0078007192e102c89a8c94801f326c00384bb113500262608c9a800f001c6338009061230ea004c00718ce002434c881518b6035433c85570a96003c5e581470e8a325c1d78f1d08161a3c33f400f811a003c0758094801f135426d8201041241c4626400780121a6440a8c5b01aa19e40038be9001e2f2c03b808f04021bb40608c4c801f136c26a9041189a078c40a8c5b00121a6434480ef0bda17741448275225a0804007807f184e0364079810f0e52305a007c5570a960ebc6c04007902a316c004869901aa001c00740eb90ca325a003c04903c6002433c84d509b600ec80081a9208209a41008bcb000e449c0878c270c2e305a007c0090d32205462d8c4d001e2f2c060c20d2259003e00780c081ab324c26a84db017e02cc05c8c6717d22f2c82080c1189a003e100912c8013205462d8125182e043c1468031008a035433680ab001e0024649400f817e02f46338247187500260048bcb024a035460b8c5b0d461b3c075837706d60de464a8c911932108c85084f7001e0d02075c03718b6049460b810f051a00c4022869301aa19b407785e30bd617b42f484d70bba03ac64a910507f632448338297191206e463380bb016230ec5f4804900fa051c89840eb98b6049460b810f051a00c4022869301aa19b4102813301ae043c0818297191206e463380bb01d630ea06ac4d709b20d4c06a860b19320d6c1a58c908013316c0928c17021e0a3402280310bc617b42f484d70bba05b40048071026604bc64a8c3b016a19b41ac91050f9d05b603680ab0cda035406380d104e5035626a84d70525002662d8125182e043c14680450062002463380b70cda0d4c35484d509ae058c61d8185041609242d18c9b1f5613048974009824a305c004817717d100260928c17001206e4644400998b6049460b810f051a01143518031052e06dc0c3816d189a309c01d80d5235200243364125824a0a3c6334125824a316c02280310aa2156426b84d90482071c11c810500420a9c10f806d0186031c1a58c3b1926324408a910a843f04942ac8551048208e410f8104854f02ac0544293a0f644ba147c12505310a360e381cb18ce16fc64c427397d2057c61d42058836135c26c8421084a32545348c90837305dc89b411d808a072c33640d589b613540ef81a90aa2135c1a9811d19321d0444c8fab1e92324c26880d4823b0d9c88e835b01a6100464840098172324a000cc9b0002043408d811f1876325425f8f2a80030a3c000811d0392011426a84db03721bb48208201179600bc33686630cf21a840db8009011d06e60228c4d223e061c7ce400180020a442018c16823b135426b8353193614bc1a98c99225e0d9c06985c309760fb206ac357192100060008c3b05420ab41538291182e0a4c1468c05189a09cc0c385ed0bba0a1c08b9117039206c40228bb7099a0a3c1548c9b01aa19b43388663126e) (q (ReplayFast.packedGroup 6 0x1f240d187ec802f018c03384a308aa005c28b816d035b06b40d187e101821fb20d6c7c301821f220b6c4a301bf18bc32f40178882128c32f84a300c601840328067018214d40c2817f1c01004e06f806500c6168417a81f900c2004c0338f81002e48120b0c7c90f5a0a9445440df8f9a22b406f827682b71f3445681a30fe5037e45687cd037e068c12f87f281b72a2c3ae40c18be613d2058c1ef0b0e44a2055c04d009215742a9823e80ab127424f881a80a7125c24f881e80a315b4862400d80fa000400680511826052c60f840f17f10146006807d00020c742ab85eb0ab217b42a585dd0156052c0a48c23188618ec23182cb00a2015461f83af01660e545ee805301ea02c452782bd080102c616d846d12f5015603e800d0156052c028814918460f8426d84d52082000418e814b014e22742f681490ab20b2c2a585dd0c76135c113805306f2251407a8a5913760b545cb4051801a02ac0a4807d0296308c06d85590bd6155c231854b0bba18ec621805100aa000426a84d709b630d405880bf17ba30fc029837901ea30f418784091882030488a828b035a43fc3838f03126628cc51288a10d2903062a585dd0c76310c2ac82171862081c1dc84bb188d02ae006807d000202ac0a38bfd081e310a055c00d00fa17ac2f680ed00a602ac2f585ed01da037c00680370aae1d14231815b016602c406084bd02c2029c38c816d02d630ba0b6c001063a135c0db867f01323bd402789b9081e00020b0c16b1849056e000805317ae103c5f840df92020002060c16b185502ae1f08c2280a700dc26d84d902d900360b080b702b600346348001081231aa006c1d102c202b403e80ab01be003438c8eaf18262f7414b8c32801b037c0e88161015a01f4055800d044e3abc5ee400d81be0a34053815b037603040e8807d00a2015402980ab000209247578c411866251461e830f08460d0434a86d3001a454a124c0df03a201f40558eaf1825037e14680a702b606ec06081d100fa1c6419280df06d630da06fc719014e17740dd80c10a9609241c191030c76037a1c1c4d509ae28a45188a090706047a1b5c4d7188231144a2861514610926376913f014e06ec06080df2206092450443258e321c1c1928f2a8377178c2f581bb08650c9638c80a700e204a488282ad01820c941b58001183a10345fc436b86d6000426a88a5081a38f4607910f09be2d021b5cc790522317a192c00109aa135c452832520a60dac65943258002103471e910f14110a36146815b864a058405c807d187e04c40e8815a86d7137c512432581560744849837703a2058405b807d015630d41f685c3188d07460b080b7015a02e403e8001063a155c2a584d703a20dac19284bd0182304c5ee8c35187a310c0538227084a0e6c4a283b715710c9605c807d06490dae19285e30bd60de421b4325987e12fc65641d18bc617ac2188161016e02b400081d1051a0dac1fd83250812307a1fdc00109ae2fbc63480a7044e0924658905307362ae21b5c001063a0d462ab854b076d0c9605b80ad00fa000426a84d7064a2f7461a8c3d014e089c211894515720c8c59f4325800213042048cbc851b058405c8ca70002102465441d189ae13641a841bb86d644120b0cbbb015605bc0bb8bbd1f2a2ee20adc0ab030901f605a80af00fa446c5dc815b177646a40ab8bbc82b702d403e828d2236029c5ea80af1772089c5e18379179a13dc0b080490c2e056a0b0c00109aa135c01d887d09be2f020adc0b500fa2ef403e80b5051a02bc5dc822b02b62f2203ec0bd00fa0a340e8822b05fa322a03ec28d015e01f40dd822517ce0584003815b17b505865f3816117b106ee057807d03760de45f58001051a029c5f984db09aa41045ef84df17c213dc19281e309b6135482085ed0bba4152192cbef17e6135426b8be50c2a2e520ddc0af00fa0de45f58001051a029c5f984db09aa41045ef84df006e02ac26b837703762f6438c8be109ee21fc79b8be5052228920ddc377000202bc03e837917d60c3c14680a717e6136c26a904117be137c01b80550156178c26b804b024e3cdc03a8be503ae2f8427b8b1703761b2c1928393213a0fa464386d3011612641a041bb830e015402986a50d3e1a9c0dd914b054a148a1c1c001063a1dec27b87dc80fb01f478c828c86f3135c26c9194814f0de4053428d8f3241dc14640eb89aa135c075436786ae19ca03bc35b0ce5000600091c500ed0a4e26a84d70a2e145443f40ef809603ba03bc0010f7201da146c0bb016a2f1203bc07702fa1314146428fa01e0bda146c077220217da139c2931945095e5bf865683a302f45f6411f9966451c65240778002095c03b40df8982020e2e1865e80ef020c146807700022fc406f8bd7051e12fc2058bee81bf1ee41b3408380ee000426a84d917ba45d43dc8c45023e30c40e88033009200f426b84db187e0d941fd91c51882020c61a86ab070602fc139869b235a304c06f8ef500fa1fe47698c33208609a41324273817e1b9462191c51882135426c84b1120e0f5a041cc3f010602e45df807d1e31020e08f8c31044e30cc0c383fb238a31040418c45187e0d940e88033009200f426d84d904e62efc03e802d01be304c0899155052230dc095829884e730cc0228c23188a30fc1b28c3103a200cc26a84d900f2) (ReplayFast.packedGroup 6 0x65626781950809031606280748d271bac04346918162408c54140b1816229141e78a3e8d1f37046e485a91b99080e24582028c07153c2a491428537180c14d46898912121457f468789162bd2117c22f1eee157a341c6870d0624fa343c6870d122dfc49846898912243a343c72d11da236c0d1893a8d07127c48746758e4a1c5c856467180e23fca292cec50a4a3ab211dc23b1125149629289828cc307c48ae461f83c6077c10a461781ae44e230ac02f016e19ca2fdc04d031a14ba2f7c1dd0505140e2a48644843b3e8c0f9825f2022160c0d2821c8653034c281832907d90b8e17184c48bd300a43e8457f805e00d423583810ace15fc1fa8d1c81df44b413a869d0d1a03ca009c01301dd173e009919a8b83004c3b444e78026139a2dfc0130bf5098e00982628b5b004c493429580260a521fec01307f9116e009845a8b03004c910456f8026475a29ac0131d5114be00991e287c7004c1f1452380263cb20fac01303e9146600991a08a27004c79b450f80263fa227cc0131d391196009846487f3004c1fc44f58026242a278c0131ef10c6e009831a89c3004c39741ff802607fa1c5c013071513460098ef4805b004c0164075802601d2266c863092a20ca25cc089072110ce00983770d8905967a9817502ca361a18ac63d06290a9602382a482db04bc0b6443182523caa20cc5ef0971062e019818a8407128c10144078c7a1062200c5ff1c990fee2b686dc87e315b472a43e180063aca079c10f01e50ee60018ff08707000c7f04379800642ba141c00305050a260018288850b000c142436b80063ed21b3c003146d0d962c086ac864b15ec38242ff8bf24132160c5f923990af65738000856b004c1bd81e51e8103ce06b80f2854b02f41b3428d851a37c40bd8d14851b05a4137c1671a5908fe6d9816b1a7d089e233847310c506ee104883710f6016c024805f115e06ec459845508e638f411f828d044e34ea0ddc20904de205c27681ba84df082441b826f10f50a5e23883231cdd0a360278049009613846d2428782ca05d46bf426f879611c411f42498bb2177c219423f8092012c11f41bb8376007c02f83890b0a40fa11fcda91a6a089e02d8059009e061427c4209891617da103c4870bed06ee02981ba837f016c02c8184837721ec434847b106d06b6001828682db41440c2416186ba0d94736415b8ac617f421f82c0818303046f882ff1bcd0306185875281630f441e68a5480cf085410d818f035501960098ea91f99018e1558e5c80c309bc13a8d5a807b09c46a6403b80063a9201cc3231ce900de12c823e802f16342d64013802e0b7400b8013006e1de40d1877d037e0b6c3ba40138026005c01b862f0c7a018c01e80651ebe195c01d80610b12160c404803906460adc3e282a91c9101860f79128807707bc8948013002e00dc2c48583170e004c00b880311ea1d6474c90eb0f8500e6113878e806f004c24f882c802f00e401b828d002e00e401b91df0076019403182b901820aac058878f00c21e0401c8791006e019c3c5824908f606ec32a85f680c30aac00985f91ec6473201dc0b10ee900de01c8017006e00ec408879503de43ba01cc061115205b40308039037e1eb201cc01300c2005c40888a90c7a018c01c803d00ca09a415582b902c2357472484071906056a0b0c6591ec2195a0adc2ab002617e4310803b081e103474d87490e7a09b47054061802e058416c8061101a2ba43d440678b0a00dc01e806680c3004c0318061007200dc2fc91df0f421e740ad82eb239a1e9c0aa8f6103090586060801710060b6457487a480cf0e241db401782c20304009806300c201940338017110a06b400a849710a5005e00b828d002e0c8c0328063056e00ec01e8209040e1ea40ca8e08841300e401d8280802f0c8c0328063056e004c0308017054a0a5c1008255055200dc01d803d1c12333c1048e1c854b27c43e242979cbe02c43c840178646019403182b7007a019c7af80170ef20aa4724865508aa38f4722401780ca018c15b803900760a04191806500c60adc01b803b007a019c14b879d055239247048ccf0caa08242fb84551c7a005a14bc03b007a06540ad8e08851b02c43c9401788e200e401e8017141e170c71941619152004c2fc862100c600e401b803d00ca1f240b681bf0f5a0ad40b08297051a333c6628bc7080e10342e74297802618f4031806708aa38f432c8e56851b22a40b681bf02c2019403182b5007200f40338d5508a20a34723846b1b2e2182146c039007a35541cd83971ca212ec72d404380861a420dfc25f037d09264138f5f0f0908fe2678f44844f3d7c440421782de33a2103c15b0f520a8c3e3415b85520aac3ce401583f20fc2009c013002a056a0ddc039007a3574724840f1cb5005e01b803d002d041e3069064802f11c42788e72802b004c00b81bb002a1fa414e8f93108a041c16988a8820f1b0c248885c802b018c0338f9308a200540d18206802b018c00a8107007200f43da87d7087a04046a28da1081e36b2103c039007a1efc21e81d19cea359c2078a0e8377018c03384a308aa128c0318061007200f40c2817f1245005e00b802910de122441640178026005c7af864f0ca60bc40b681bb09121ef20ddc1a305ba1df200bc013002e1f940d187c4802f1abc009801682db))) (q (q (ReplayFast.packedGroup 6 0xdec1bb85cc8d2706f411c437386e61b2a347c00106c20d54652468985520aac4a9468190322ed2325c86b06462002128c75702b1093e127825100e917d623f8489160d0ed6562832316c10e1e1c383b48b6714b487d8f2108a90e1e1c386c68b2f17d425384a91bf9088e111822d0abd0eb61d68d108a4705c4684450382f205ec67c43418d9a0d0210bc503042e058c3a0450b90ce142c65e428185024252285c4e70cfd140e09a869689eb122c34444e588d61a4a24cc60d080d040e0878102891f048c79542638a82098a161c2c309e9116e7bf850a88a7162422d44298aba148a1e9cdcf1b12057c68d43ad82c6059c67a43a78e0a398a1b6cc7b09161dc2113c22710ea11b4428430181a20fb2060c0c106010d3e1b6834a848f23dc0d188e081231dd4048423d96a208f4249848f15f508f65848499166508c67768731002d05867028ccb073637ca048cae315b500f63c2803d089604b46c1803d029605843c280910b46192c01e8145025a11441b991b10f163f441a7812115a21cb43e886490bca117c2aa8405047e02fe555846d156902463c2803d025a112c6c1803d0296024405f803c8123112c01e812d0f0a02440a58d828123112c3c2803d025a360c01e812d08a20dcc3c285a31fa21e3c8d8844b069e051409080b50122036622f84610bca3d5a05ac6370c72176428140918d1e128c7e880910e5a3e44118879d0aaa0364123823d0169091e0b78db4847b16a423687a7158902463ce87a50d1e01e404840b582de36aa059c0b31cf500f675080b5048e00f43c283d3074e08f426443a787a602d412385a321321eb211ec3a7075a3e44111823c87a71e14123803d08510a060b3816319f1091e3c280b5007a41dc0b58309212900f605a85a3007a027c229878b15a100f601e82470f0a02d40648fd10b4600f439d9093097a051c83b83d30d4e16a46a081771b6900f62d18785026202d40649093028e114c8b284bd1fa20d3c325878b0f1e114437f83730e5a1f442728649080a179422f8281047e00f44c9897908de2622202c4050b2d134e1828e5c88a702d40648131212612f43c28fd10b461e3c05a90770f0a1e843ce83d3081e11441b98e790b5238b205ac155016a0586098845309a502860508d90816b02d40b087850853168c22584c906ee25ba05ac5a3016a0ddc3c883e8816b3a843c28fd10b461e3c3c28161016a1e447ca86b4816b3a843c28fd10b461e3c3c280b502c31e142d1813108a61e2c228842906e60584568872d1f2208ac3e88ea107a615542028ab505a628fa0b0c78508a6168c7e8878f026211441b9879d0f420584369840f0b5239e21e9cdab02ee34e20b5c5b302c633aa0b0cd651d1a103c73840b3878a34d2048c16b0f4a02cc1cc80910d021b540b0840507a502fe0968451236202fa365c37707611aa628c8288817f0dcc1d840b58f321aa438385a90d9502be05780b5198502ce05c80bf01663302365c6cb1bf91eb6065809f04a9134e26983b08f4f1e9c71d47a98b12086a3d3ce1309ee38ba382c5a91cd51b862a48f0e89cb0844272416b9a7237240b58daa847f08fc6e546b38d661b8235ac7990d1e055c35a87050b5236d23d2cccd19be16a466b47a19aa635ac2d48d648f3b3a3471c85a91d211b4e71c8d53081e38b20acc6d302b2340c0af8d7482b305640ab8cf88e0b1c146e047999c0e3762050c16702c633da03fc07f014117b62a58557075d03b62f685eb01d91e5628c82848f27375c1828de28f1701cc3c5479180da01a4228478f86f614cc3c5c06f08a11e165bf844a8f03487c8bb4745871a0092030c0610e890f367738b0f1dce0f34567477d8a9a3c6a3bcc54913151dd628b851515ad0d3e1b6834e8ed30a8c4fe475d8b120ed23abd16122be050a3a9c5a104711ae612188c9055222d2107c213041d1a7e2d186b90a2e26ea163c69f0539018618382fd1c7d00f61638061007a3832163c2db0089011e0b481671a5501165a382c7172d0106023804500823462367c0230d9d1d262d184e9079e3b1a3a2cde905f2377a012c025217505d66898d8502ea37ba0b0c35702c11b3e013814289a31b3c68640ed81da13423a0c16719cd1cf61e28e4a8e5f3e042d08f9a8e5304f401641d7809a075c03a471781860d32383cdd91a3e057c6c947059bb2055c6c9416582ca34b46f8815f1b3d045e08b81191cad1b0605c80ad1a7102f605e86c0818b012406246eba2be0282370cdd9060e389236ec1dd03c60a02143c2871a19066e0cd81ac8da736ec68a816b1b0d1b3e0bb8d7e850f0a1c6f446cb9a72057c6d546c599c6059c0b18ce08d8302bc69c40cd86e203322d9cd0502ee35da2d8c181030601d229bc5b30a6e16c2180ce251bb20c0471346a79b8205bc6c940cd819a1a9a35acdc91bfa055c6d546b386120c146f346af8a66141c03a4369809e0da403a46ad8c1e3ab2355c20b0129040e06b81028d5336d40af8d408d4f457c8c546a589b6152c2f69007035901de02380768d47216458446a18422360234fc3a307a20f3c559469782ba085e34b8171042d1a5e67d81771ad915562aa869719ba0e5466a4697872e0e6473b46959a3e37040b58d928aab39c466b839b1d1910161e183bd1a650d0e2ae85551185044e2118113008e00bc05c9089231a1d5c36685150685) (ReplayFast.packedGroup 6 0x3292048c00109aa17740dc811d07ba024423b83230c66222a08ec1b9070a013c02680010bc6154408e87e505261024829823a837306e41c2804f009a012c26b8cb918c2328c13987b8847b001c2f185eb0012075e22184fa822b135426b880f100e1444402400980020c742f6804f009606e43ee827300120246027838503721f7402684d7101e201c21e9052800f152c2ee863b000d002620487fc800f024400383030012075c25d854b0aa2171c2898377049e04b415687190229075e2ab854b09ae13640eb834b03ae12ec2f18001063a17ac2078c11025a46c421b80990025075e25d85570bd6117419e40bf8116266a048c00709ae135429583030976223443940098606001c25d8cbc800f0c0c26b84d9069e0c2c0048001063a17b426a84d7000e311461f8c3d072a0ef45588aaf0a222aca045c4d709aa024456c872515c1001e2ab85510bd61174264830b0012000418e85ed0606178c26a854b09ae136c05f87f50ca61724045823d0d9a0e54065904118a2137c19f8449088e10dc0eb8007126a30ac22c8b60867f11dc79a423d8a96154418585570bd611740048001063a17b405f87f50b9213243298303081e0cfc604812d06ba022c00084d509ae08f479a846d076b0ed42888ac2867f000418e85ed00120c2c05f854b0aa2155c2f5845d0fea1724264865300fa0c0c251833f08920d76223824e867f168c26a84db067e1bb48208056867f022c2ab85eb08ba000418e84d5067e1dec57b8ac2867f155c2f5845d00020c3c364823d077a144419f40bf8aae17ac22e8001063a17b46558ca5072a0ef405f433d8fea266a185c30306f6135c26a888d20f61bba004c303188601f418584c9067a00240b18c1e867b0004654835d0946328c18783bd0b22168c32983d501161b94368849d0679164665483bd1972000418e85ed0872128c26a84d7008a164404883231636323458b459180020c3c26a83a3067e144458c430b89aa135c446837b18d641ec1858c7e8607000408f86d50ca61fe426283dd0b86465c40085570bd61174045800109aa135c2048c6906060c2c11e8f350f9e11b42c883b4900730840af8bf29003102462047fd872a329a3fcc11f0daa310c26285c3061231aa3fac4d509ae011415e847708da2b0a3f2c0010fc3102465946d584ae047a34cc0010fca32c208fc0010fc232f208ec1b9070a013c02584d509ae210c44188910e4a047a08ac001006a311c65f8c630daa01f408a83610d320472289c0d306ee144a1b5c51106d5192e0dc804f0096000426a87dd0c961e7413947f3872a32b23f6cc7f060a31aa3f5c2d112d11fa60a587e5881a30323f0c409196d08662ac84d50a9608643fa868282371f840004115822a046c60147e18812103c60547dd800213543fe8323107d1f6e81d906920d51f5e65484af1885055e6218c2f02ae307a1f7c05f00b20fba101c44b04051ee627b884089530a74435851110d90e1602f805d0709091e123894a850f0e242544175850e16a40ba433f86ae0cfc7e583d487b70f6c3dc434b9d820d2a3e7c5f92196186a364c35d0d920f5a03bc1cb00ed02b605780ad19951f1687d84b08953172c50f8dbe894f12a42538dde8ed3068c1ce42c985920a8a059c7cf01650b26344849305911a263e286890ed11ef63de89aa8f9f0ef41e18d30897312e453047cd916e23240d188b48f9344fc3e644e98f9213a23e6c1f30b0e1de43be855e8f93128c3a4900c8f8f270c1d147c58d122642180c3710601019e2c480668f872b1c1e58b068f7f1efc55483d115f11efe1e78aba8f7b25a40d189568e9b1d3452c44e595d613945ce42a38546255c15489aa85470aac15146678a2e1a0a151c9ab0546285a319c5790caa18ca0e6c1cd169d01160228ba88c13068c4f444b98cce2cb219cc31709710cde19b833884bb182412e8f448f730e248a447b58a9a154c2e243a7874e389a3abc78f1b7205e46b644a5894a1d5a056c0af015a34522ddc5bb0445039e00180e68f63110463e47ad83be069a294c471087614a23d3c07100d20fb2294c441157900961dc80250f290ae630f821504f60ae2293c5290a4e01d23d2c3711f7901ee03c807b19851e862a685530b9103460688eae8f3b11cc23888128f3315e431c465b91fe196a3c7c16f02e635ea3c2c30905fa389a3bac69109d20b5428e46878d0e2cf424d8b1486630ccc1988073229d1dc601380f88eaf38cc2568dd68e830e241f2432986520f9239bc06d11f519d62c586748d271a4c25684a51bd91a4e73284a91bd50dd6239837483ef07dc34947318a9e08e22edccbd196e12cc62342038bee176c10145d18e8217422edc50f0bb50b9617289e48bb71cc449e80030916121453882cf134112c625885da8e0f1cdc38345d18ba212b42578e888ba337fc2558dfa8a8b01c42a242f98ba20bec17c8dd08ba338541828dd28963174470184b11bf91d0625284a9094e37e239dc2d912991cc62fb87310bee196439bc4a50952380a398c6590e0f38142568e8e8e0b11b453945cb8a9a154c2e546d580020c7462b8c630e6e227c8a5419b84c2066a369c28b14923ab2366c00107360e545e746cb88ce11c456443598aa2152c1ac85c48d8f000418e809f06a11ad66d38db509ee3622353c37b06ee17220dec2350b3607040de8f9a8d2f)) (q (ReplayFast.packedGroup 6 0x7cc393806503fa428c0118f051e32063401581dd0a1e027c0c081450b6214d41d88f4f05ea1d940c1818103e61c9c78281dd013e0ec41b4837306a60e4c09c8201221a041400491af04920262004c0410946195c00481c91c32385c2058d4e8013045c0048d46839307240e58e5c8013045c6b18d6b19ca359c6b28cc7077e002208bc117065233742058cda86531b043aa422d80ca3c1411681fc864f12c42fb4223845a3c12032c0650273099c09c8fa080cb10a478285890c5a01940eb82b280cb027c0f9907500ca10a478285890c5a04f4016876503ae0c9c7cc83b30bc20ca2032c4291daa07cc3938f0503ba027c03281810dc20544193822286bb18444b04359884a107c6d742919a360a4467c421b8202086a1abc357059e0b4c4d6435785ce16141ab84ed013e0b3c4d283590eca26a21acd021214e0f248414357859e22fa1a8c3770eb50d3e0258f6c8697159c4e2434184860d0448485a1069e0d2c77e434f84860c2c1a7849111f90d2e48485a306960d3e121834f11c623440d18904869f090c1a086df12110d2e18a89048683090c24f88f8867f292c405850f158d0cf615586b8863b15e483e430f893a0c2e1858303157d0c2e7838a410c122af2181c49f155108f63e183d1079e2aaa11dc571047608f410e897a814f029c24b849d166101d62b8856b15b1004e03a80128133464c04c849723250b0e50c8b77034629ea15ec00323b90ab62be8112852715dc29385c484e70b6c4bd423d8ae215ac561423b8ae615c447e422f9516150a111c1390e51086e2ff8b54832b09640ca419383260fc210cc1f90239026624f8098841f46a4140420b8466071a102d1a920520a02000c0010b75039e00080e683af000411141d38002459a0e7c001041d071e000822e8387000429c41b9800226620dbc001234505d60008d5082af00045014125800225ca08fc001070503a600080e8823b00042db411b8002423208ac0010585044e0008ebe821b000476140ed8002157a075c0010be1024604883a281af042c084802100d202a206ac59b118902fe0e783a281433cd405040a796ea12445a640a196a612445bd4099893a2bca048cb75142a0bbc53b408b9a1e059c0b18cf2808f02840b581750b52011a009c0130eae058c6b7407d8bf2186203ac1690ead010e021817302d205ec67d40438086148c6dc404382ba059c67e403588721292003c4bb000d004e0ae878e801b0e943d2400986ae044a003c37708b50006006805f00b6002422a854b0bba18ec00681b90012001c000831d0c96089c1a881471e3900260068385009e012400385510aae17ac26a854b09ae01f400484bf097a010c22e811d10ce17145fa804501160814237881e801300340488008801b152c2ee863b000e00d4098800d2266139c009800d00020c742f6867e806b004c08d84e7002600340038001063a0352009c00d002600d400381310aa2152c22a8f2b0d4d00d64478cb9024a001c0988001063a135422a83770bda32a404582bd07a20f2c58c4013800e000418e801306a2052c34c4013801a001c0098cb90d32052c2188075222a1fb2009ccb1000e00042ac84d50a96135c34c814b17a6004c6548397197a44ac635821b1c7a082c4824013814e182c3f6400d800e00042a8854b00fa003401a800d00fa139c00380010a961774009840902362f440a2839b0c7617040e38c2c8027001c0a5811a801b010c2518007000232c41af800d0a96177431d82571979003600685a3195202645e9839701720f5c3718679002502660008cb10fd2001a03ec00700020c742f684c1097a047a01ac4bf097a00d42e287f3017d010e00384bf197900d626b84d50a56001c25f84bd06f60d62009c40d22d2303403c8145185d003600384c11979001e000831d09aa135c26d800700260174026804f070a00346218945188a21b443f8763035244fc44a84750d8e201a006c013070a016c02e805f000e000418e84d50a96135c26d80350952003425980430d8e401c22a8385009e013400084d509ae314c82984df10fd010e006801309ae001c26a8035095211c408a400d8026001c0dc800d0836113201ac013070a012c0248802801b0e14027868f00960034026803f000200d460f8c61194632e408881cb061e13dc1a086628027001c000831d002601f42f68377224601f4000831d01321b1c00985ed06ee010c003854b0bba035c7c384550a1a04cc09386a501da173c31d87da81af00047c387f7081e303a03ec043000e01f411d85f680fb010c009800721f63e1c3fb8c4500fa2124655407d896a17da03ac001063a199410c4043988601f40098007089643ec7c3841b0bee010c03a83770fad010e00087f719720d8401a84d709b604340968133024e303463f8c1f01ae074c021829103863182009c00700020c742a585dd01d617dc0eb8351002611cc233811b17ee3c7431d84d509ae2ddc0db851116cd004e000831d03ae0d44658840d181a2fdc04c801302ad075e00380eb0bee075c11dc4710002135426b84670476139c1da423b89ce1b2a0ebc0070bee310c2568cb081d703ac00087e1197103ae0038001063a075c2f680eb0bb617da0ebc00703ae03ac28541d7800e43d42fb40078bc617ac003823d03ae024208ec04f009217ac2f18443070a012c6108bf31ea2) (ReplayFast.packedGroup 6 0x11420e5c05b009601741548101056e36720e2c5490e6102ce0598b7f01660714024804b039620cc41081bf042e081c3ea8141103e11a41d642078096012410b88210036006415d81430a82121440d41cb8166125424488510a82126c41e40b3838a02cc459849f039502ce0e281cb009e012410384730165081e2fb81c50396127c01441dd869e365c8e083df101e0bbc3dd41cb906e20cc0e5882103ba207c02a804900960d3c8e084bf0ff611dc1d641dd906e115c02941cb906e072c251805b00be11541a741c5838a0774103864f0375081e027805b00b2012c02e805f040e20dc410882b0a0e1abc412882f0a2a44ec217881b087e0d6474042078cba17dc02d805900ba017c357848108f608341168207108e150442f422d9086150442d4207879e1454103420d8a0e21042a08856840f013c0248e7d078a34da0eec1c5040e208402d804f0096017c22a842f0397120c40d41c99c7a10ec42341c580b6017c32a8651038a12fc22885931fca00a424f805900ba0954024804b10561e1c121816a838b013c025842f00aa20dc24d884e834b01240258216833305445c281548317342c0b3816319e1061e24f882882b319447e841299be205746e34035806a2742091c6450bb23dfa088c0030a3203aa087c39d08f229da081c0e5017a0b3c4e581a312bd02f60728a5f017a122447940bd81ca02f431e802914be2c0424d8a6e817b02f4072c0e505a60b6c31e89650206122420988f282070b6c16980ef92ce126c4b240e5817a20d416982db019b127c4b240bd817a0b3c049849f132502f6553849f14bd02ee31583890b12075c4ba40af906a2132049c835139d01ee76d8ee3135601ec580899c80cf3f9c8f08371013e4214280836500cd01ee03d829d1db200a203dc489132101de19a8de68063038c7f7402180960a0200ec07705a601dc00e80211a2a00c40a58ce5028e013468d804b19f20b740778d1700f606947d1809f0fc60dbc3e9407b80ee0b7400e80211a2a00c40a3900f0efd01de0108d1500620074786814700ee403c3f7407785a2008468a8031029633940258cf9003a3c340268d1b003e017c07787971a2e069404f888b065a204c1918d2e803b008468a8031029633940818d29009a346c0258cf900b60074077874b1a2d00760108d150062052c67281031a52016c02c801d00ba017c10087ad0dd6345c779827505ba1eba018c03113b2330c0108d15006234fc03b8d2f07360514681807b020634a40268d1b04d209ec25b8d1680ef008468a8031028a340c03d8cc3020634a40268d1b003e017c03b826904f6345c195820d0726024a03bc9d90063330c0818d29009a346c0258cf900b633940188d1703161d2c00f805f065e33940258cf904d203cc3468713009a346c0188d17020634a413c810f004234540278d3300ba039426e901109d635040e584f706b61854290800b0067168c5684031841a03ba010c17d006200844ec8154804300c40108d1700ba00740d382110612002a010c031009633e4088804f1a66013468d805b00ba00cc0e280771a5e02bc4ec8ce501de0084100868d019a0a9469c40af809a346c018804b19f2330c10680ef025101de0918ce513b200c60268d1b009633e402d805d02b2339401880af017602f400581871a2e03bc1008076830f016c02e821100ef03340c5403184d2012c67c815919ca03cc34680310222013c699804d1a36007c03b8d41030e345c7a7818b824634ba0c3c269009633e40ac8ce501e61a3434e80310222013c699804d1a36016c02e80e5038a061c3d98199054a19cc66184dd1a720d541d58d2e82b309a40258cf90222040c694804f1a66013468d801f00be09ec68b81c902b2330c10687b303161a6c1aa867b1a5e45e404a4159809605f40ac41c982fa012c057815982920562081c04d009633e414881c903ba08b40818ce4845b08b40258cf9028a05bc681422d860e345210fc305001507760ee827119c9077613489d88393012c67c804f1a66108c69e841b09f504a64ec8ce482072e640814123881e34fa010c27501e5002e091800b039237640ee80210d2a030c094818483bb354c0e48dd90042048c34a80c30016424c11641239c7207246ec81451aa6002c2058ff71c690086091800b0e2e0d348588e310042347c0648ccd20f2002c1a680c9199a048c8588e310e2e347c3428679049100861e18d1e801709940ee8e350652364c005914d1b81002e1948d9303ba38d401084271c5e106c25e8e311c72128c0b88d1f001641dc66640218652364c10f8dc121ca00840b891731a3d07760ee83491aa50ca613283291f7205dc68f43498692100c6c94349839237640a2832982de3702132cdd9039307240b18d928493462471c422d9c6a07762058e38839307240be86b28393388c0ae8dc0832f065c69183bd1a49065e1e1873c822f10846cd40f9895e12b472740659e0a01942c48009013e07cc393819f01f2045c04f81550eca3cba08bc155070e01c4795410d82fa045a07cd0a31e0a07cc393819f013e04e40a280f922a2489403883b10a02170c020c7070bed0026032802303e6428c09c8589045a04340fe8727031a067c015850f013e00246a1826501f2454491283b107ba2a640204117860e065a020c07100820d247ff91c280830bd421780988013)))) (q (q (q (ReplayFast.packedGroup 6 0x75c11987c91ed6026c76484c5229a05ac1828d568237019c00a809880cf07bc10685f7037e13b410c8067023638f415581510e1e145c30e874f0e1614f41678a3e82a3168c1f283cd02a211c41678a4682a339443cd8e888237168c1f282c71112046c1678a8e8237158c2d18323052e19d48b590c3059e1d32033c4ed03de08340df85a30b0e027c0338975152e046c0d586cf02a210c40a9421983de083410c81bf0b46089c03387bc844f083427685f7037e089c2448978844f01ec3878489131907be0f785e9040d086623f81ef0bd217da103c207037d083632887d0840f168c1dd41ef83de2a94102c2cf00f507be7f285f303de127c4c682cf14ad07be0f78fe50bbe17e40df858d0c7a168c2b185170776081475889c90dd21c6c12087350e9e1e7c22e845f028e1df2102cfe50bbe06fc7e98587061e3b742ae820483df06fc2c384ed092e07ba102c2ed204107be2fc858d040208142b18517040e25a415581ef1a4e42a4869420785ce0b3c4d1835712f5081654a8a7483ff0b3c53b41bf837e07d40ff907f0fa200a4102839d093e0b3c4c7420583fe1f4401481bf03ea125c24f8b068407125c5b541ff837e17da0faca890bed03e607c8de10956377a0dfc1bf20fe09342cd870d2102015c0f79077047213b414541dd943609dc5bc41cb88762cca0dfc1bf07462ba4032847f0946019c53b81a3142906fe23f907f037e12244c741bf874606fc19f81c9834627ea0dfc3a3055605fc2518e3d08e205b46f1879b1bfd05b67fb816d1ca5046e0399085070d03ae2cd825f000607e4316857d055a093402b91cf1faa00d483b80eb0d5a08e207ecfd707b1002607e8008803f007c08d411188961742000c0010221019e0008066801300040044065800201920ddc001052506d60008202836700042934025800200920d2c001049d0616000879482eb00043544143800216c2091c0010865045600082b481ff00042df40fd800216b205dc001052902ce00083fc8157000422940a5800214d2051c0011145017e000852e80b700041f14059800210a202ac00103e9014e0008518809f000427c404d80021192025c00107f101260008114806b000418d402d80021382010c00103fd007e000838a803b0004016401b85f600d200cc1631a11001e2cc80ec8003008400c800100a601240258007003e212c00e823f003611b423b90ed0099007e024805300320004027804b085e12f410b40078032001c029401d8092012c26082168033000402d805321620692000c0190146000431e801d02820db200ec0010faa121c3ef40198146014c02c805f00320fb40f7824d0b363dca00cc01d0146014c00c801f1e1a2ba483e85b907dd007e00080a3003e015416b878c80ab122c000401f91560bbc3e5401985a6028c00c907f10ea000431e8053003e0124025805f037e1e74113858923c202ec197816504fe16f432d4007809e012c003842f00a9028e0298049009601541a784bd00bb12ec140405580aa0002026c0010ffe0774181403f8c7a0262010c0010836015200ec2cf05a21dda00dc83908da212a00cc04900960eb40008053009e012c3f8842f00a9001e02c8021000d00060008029016602ac00080290376194c029805b00b20124025803f0bee061400c81c90115006602d80590ca6061400d80190a82007201fc05b06a100760a181a4800300fc00e80ab009a00043e587ef034622aa026c04d009e012c7c9805d007a0b4c3db87d90202369c20f8db080bb0b4c3f3404d846e1664029800100b60134024805d0146029464383430282179c15b8239049a03f40a282850fb503f602d8204814b028c02983dd0c52006c00c801f0722050c10c804d00920bd411a40a3859a08dc02983dd000203643148019003e0e4409280a501461332052c85f092a20ba051c24905a6072c3db40018002014c02c805f07d23dfc4ef85d90c91008602d805f040d000636186b70a0e18a40298019003e017402f83dd0b3215e4390839101da14c40008600803b00740248020803b00fc02984bd069e213c027804b003a107c2108da6803b012400e803f00a6012c25e822c807f02cc0ba85070092007402d8059009e013401f804b0bee048c4198773112a028c05281850f9605fc1e98d871bee06d40d980fd01fe0cda091c05300b2017c1f6859902460f9a0bac04900a6016c02c804b00ba017c0ba85410c1a0fb47ad82f5030a09420bac50702ea21b4027804b107a208419d8da702021f020bac47302e906ee029805900be0fb20bac04900a6016c02590b10ae902ce43d8489106d014e0ba81bb016605d412a80b3041a01240278053080a1fea029c0b3041a014c00f805f0656155402a84c9028e3b3212ac04f00920952106c0b302ea0124027820d04ab101441b420d841a470402a420d809e02cc0248497080a207a0bac20d016605d4283882500ba017c299804f009a0124025801d02ee1ad20bac04f00921012055c2f50156180c0ba42498fb20b5c3c4420d816601240278405041a20cc00e804b0492095411b883700a605dc0ee826588ee36ca12ac05b00be11442614249809e0124202882f00b6013c025805f08aa38f42178db11d06109440d420d809e0124202801d00b6012c02f882f041a115471e822d82ee36c2106c05b00be130c31982078b26) (ReplayFast.packedGroup 6 0x48c076800d05060af414c81e71b7d003609180ed04be07e4165806f2352166c12f80ff0006003429282390236016c8588040823b064409e804a81db18b40fc811d04be0b2c2cd80ed235207140da81330579048e31681f90b72170c2da825f1d9601bc0e3812300b606d411c41238b72000c31d865881ef05141f081df050901be0fc825f0596048c037862d057a04cc07b859b050a04bc8d48239023a093404081548267097c1658ecb044a063475689b101d606a2091c06904be000c31685b50b8616e4091812b051207e416581b7015208e40c68ead00964022091c0f7077103fe12f8123050a04cc14481df01fd048e09680ff04be06d409681230b3607e411c91a91fbd06d60ec81d50505048e091811b83c617ba08cc50d05fd03a66af82751c1d03762d187a68193125c4d44093812605e40bd817319cd02ee68081771ae5007606e8fa3056200748d280dd03e60b2c1338fef1f46179c6ee80bb0c8a0b246ce816f1b8902ee00e91d100ce011612b865e803b007406e81f30596099c6ee84191e0e026200ec0dd1f4607cc16580e9008a428c1338097003a019c05d862d062e073c2cd80c90c86195a074c12f0e9503267828045019207cc06e82cb0c5a428c1338097003a0c5c0e7859b1d9217847d183130426019c074917104fa461c261878b068e076a074c1e109fa43ca06ec147008902ee0228147056501160f280dd077207cc02285e705963c1c44381190cae02ea06ec0dd1e0e07cc443811903ca1ea45af80e90429029e1ce80a681d3195c00583051aba396c20783311c91037678381f3110e046432b81e5008a179c16580bb828a1aca022c1e51e0e08540f9888702321de45af804501760a2c06e852b038502ee08f8215033a3e8c0eb8f0703e6221c08c81b4808b07cc443877916be0854316850d008a0374282828b031a000c7d1811f01d20c6405d404583ae3c1c0f9888702322d7c10a804502363e8c0ce811f036b03dc0a2813d009606d432b8d82808b04640f9888716be0b6c02241d783e6221c5af82150ef207941dc828b01ba14ac783811903ae070e32b81c283af08545af877903e6221c0f283b90516037408c81d683cb3c1c0f988870232195c30f87a922ee3fd415b84c70ce20c9a0edc1c303af011416d811b82361f1a0e1c4d3001506fe095855a800f18a40034195832a283a0dcc9810c6a25fc28b806711720b444b1872d12a226142c691f8832b102c303417d8bae0cac1b884c2813b027475690bc82bf430c14f85cc82a7189412e40018c56000208bc6c3020503ee07d811681cb18bc07241198c5a1f2203ac56500e902ae0558064822b0f6c2d240f182560ae205dc13d0039013e08a804f098502e62d19084815f2b242368aec813b183c2284093812605c40b78cee812733f40bb8d6e811f047c17b40119992330c0af8cca800b00140498011011e00a41ee857b075e172c3da81e50175023e26e80930022001405780b9013a1eac767808f0caa3bca047c57b011e11b44e782cf03722a9a047c3dd0052023c4ca8e8d077a3a1205cc0050126004426e8029064902be002801109ba024c03389b30c8d024e22b836c811f01e403282db0e7501e6057809280b301640e140518cde1d1c2d5402f80521972008c02f002200142c289df005223fa008c02f23fe004403382d911ed00be0178e9e800b12540028067165e00be16d91fe80230b3c8ff400f927211ec48b4005800a47fc04782db129a252c28b89471512271a002c005001e158c8ff80110e2a1d6448d890900ce35245784011800a0fd48ff84cf0c462bbc36b89f4800b124431191ff001e0fd41fd846b1f1e0e0402880b91d621c5437d80870e3a1bcc20b811900f21c7c3348439079215fc0088e3d098a023c89386770cf21b640b980050ba609b4017400582fa0d8c2b184cf0cde184c18685a7048a19ac336800503d9023e16c91fe805f09ac693401187ea0fec2358f8f0702014405c83d106c63ac438a86fb010e1c74379811900f2111437a867905b2023a007c011001e47fc01782db15e100be25181f515d50046007847f15a9003e1fa91ff099e188c1c0832308d615b41fd8eb11f1e014438a871d06c612ac37d86f3010e105c08c807901e200bc43c80110dee1244007402f88d60fd47c7838100a20f2421c80290985004605c802f0dce19f41ea808f07820ef4335831103d2004208cc3f508d60c8c20b8119082104060ca810103b6054a087c10f14d5054623f848914a504061c981010c9e05443488153091229744e98f3102fe11c422087508357193c18a419582a206541788151053a06560ca8f8b09121d7c37c8f3113a506562448a5c80030fdc4be800082a717dc0a8c63d0052040608081510e7219242ec8636820318bc0ca815302a2106c08080d9089e09920cac49b02a1040608089d282a7054c0ca8a7882a7054c0cac49102a1054e0a889d7045e29ea0a8cf9302a605445378a6d14ca18d4533870f0f3229aa0a9c1511f2629bc5368f9313aa17fc3618a6307ea188c78686b700ce259c533819511cd054647a8f9313aa29b415486290ebe1be47e88a591f52320416d8a6714d6259c1d4905e822707c46be4067a0fe019c114811282371a7c03d4113840e046c03383c7204a3f941588065027200540df85a30b0e189c5c783390226)) (q (ReplayFast.packedGroup 6 0xbb417240c9800a0a74028896b05a22302024c0031fae01247d140b58b460112040c0050bed014600285f7008f05fc1558005008e38f4028404780ce02cc02385a3000a3fdc2d9847f000a09a43cd80670f26066401b84a701023b72044c269006d01460288269059e02d40808015011102d616c82cf01660324134803708f602d2064c0672382005447140b5859e0b640338269000a239400a80b5006d02ce24280670166005416c82cf11cd02d6233816d1bfd02ce134808988fe00da023d17f00a20224327817f055609a400280671c7a02d4238846705b224a44818015238202cc225891d0c4a096c63b85fd008d02d6002816d1bc502260bf82ab000a379c7fb8e3d1cad0146028848b00ce005416c847f125d0146033848b04d2014413b89e480a30b44123404787e6014201bc2cf02ba001410480050bee077417a800505620a8c0338721006e047438085e1235e08f4023403780ce1c84002918715a23c247dc8122805304b48d84005800a00a405a4005831202240648037000a2c7a0c4c4970111058e14f809d832a0742044c06702c600dc0148f0d013a066c4ef82e11512021c04489a5135e06e44d189a88113022416c8682811302244de82ab0bf20b0485c8928813b00dc0b180291e1a2a240ae818d013a0bb410291d30311066e0148e92831b26bc1678a7c810f019c043892a831307fc4d441878992130c2e587b50262013a0b1c0290e8505764b482d900ce23a2064c0291e19029e60d83332356057a01bc635005300dc014408785b201ea01bc037010e005420a4087810e0b4401b8aa4810f019c01b849f1225010608d82bc806f019c0538655010e2dfc06484ed0d0617e446e82eb0082231c01b850d13c61d1c74c815c806f0bac2fc80370eda05767758595122100de12c82eb0552411c4a085f90c421ac437c8037080210d4477841d0e7d010647888dd05d613b434182a9208e25042cf81f90082403a064c6550392029e03384ed010e1a0c06482ed014d032627680870d06000c8d782ed085642ac3b784f3068102ce03388f0814f42ac19e82c0810f058c059815d040219545bf84ed019241f480785490a9e021c020c0a70c1e047c0c4804082eb36f456081c10b01021e043865502c603248c882e120fa158412f80b30bf205d41548a2f06d618fa0bac1630192464417080b3208e195400a8202810f19540b180c923220b848078135000646bc27680b317262b6431f876b0dfa00540438b62819319540598163002a0b64064416382ba195421680b382ba19542c68163055243ac16c82eb05821dbc38584ed1b1e05d40598ae9035d05d600a82a905d6090c875876f0e1615a42fc823109da0b04100817515d2061c24b8b02830f20c424a8ac282eb125c044416385da058a0aec1a305ce05740b1c243215613b4031415d834619544fd40b385a225b204ecb6515be018a044c4ed01120b644d2807b0a2e26a2044c9290cce24aa030c1e722ed01760c38b0b092e2cba029c19f0cc2178484f40478a5a3c8c78b82f51e560182018c5e51fa5000601880011b2e3b745568ecd1eee05740da84bd05ee0a32018c00107ee2dfc26084bb1dba3b341c681a901c602cc7bb818d0b86365c17b81bc8003000401884c5229a3b32018c0311d9900060008053008e2dfc32b801505ed011e580804680a7000411b80479b2e0bda000c0011dba3b341c68089028a011c029855d0a9a061402e904b10ee0b14081405d888e050a029cecd028a3b742a68d9700be066c0818877097e18e2023cff50562077c0ba4001808e1314224800122ee0a640f38edd0f4227ec3b483a28003131422484471dba3b341c684a1099215742a9808900ba04ec4d98053244a000404e920480a702242a9855d071a058c02981ad0bf648120b1c2ed02c6127c34441639b2a058c6ed405d808e00a432a89fb008e0e8c177839c808f47047668edd0a9a01740db84c5099211245bf8b9b00ce41f42ad856f033a3b742a691c11d9a365c02e81b7098a13242248b7f173641f42ad82f700ce168c27684f103321cdc83b8046836f067476e854d071a3b3409f8d970b4605140db84bf0c72040c029831e836f041c0da88770cad01760ce85a3238201740c184bd1d9210ba02ecedd1eee06741c6805d035106d61c683f716b210bc8ca84c283530fdc5ac842f232a13120cec5a3031b47047668031229a0b8c780415d8062453426341598a1a145c13f8062826718341c68000825f09840fd819d0506076415e40df828a037a091c5a11dc903ee07d8d9b083e366208ec2f905fa385207fc17102ba341a076c16f02e233d206fc25f063d036e143846280c7018c64f8a1c80c7036c5028063144e08dc0768a2c81b7121450e80ed145a036c51586c3142212544fc40db9452018c51380ed145a194c2cc8491142219142f28fd313de036c286872d1d6e276c16b868280c7037c50e80ed0052018c51580ed145a0b4c39689da80c728a406f8a1d01da28b42d1865102b23c34512852b12b60ac428a806281bf03b451680df0d060b4478389da81bf03fc0768a2d1d56128c2d180de81ff019c51540ed893e27e2075c00d01d6165c2fb40eb801a1322037c4cb064d0036783800d0f060262006c25f0e020032020c25f00060a0c190811c801b003412f81f901d60b2a006c06f04be) (ReplayFast.packedGroup 6 0x7e16982dd0102007c475848911c9007e169801f0446086200fc7650102007c1698a83021e007c04082d31506039423f813314ed0206169808102020862040c08116fe007c07282d30b12027c05181131dfa017c3b28a5b14d6123453b408185ba0b4c2ce401f85ba0b4c0a8801f0202238a00fc2d305ba054404088eb003e0f24472822f092a23a2117cb7f238208ba040c08102a3039416982230432007c1e4815101462dfc24c822f807a130a0a8c2d30446086400f83c9045e3f9c0a8422f9fce257200fc01f05a60b7404080ed8b3a23aa040c2d30446086416e88e508f6120404091c120bd007e1698223043203942c4809f02261594314815712ea168400f824b06f203b48528a7f0e0a1c8c15b40ed848215943b0870b0b5e14dc2c5850d09c62962072c2d305b6259424a80e4817703b405d40d996fe0362116cb7f1f2108a61128b7f0e55089e06f8ffa844b179c380422385a60402072c0e512d1086610c8a51044a088c000830e84330864185849b147d086610c82259486125451f4219844a292c10c8edc844b18346438223948a122451f42198b46086402285a30e820e2434885531dfa00f42fb8e8b0a523a3210cc3890aa62dfc77e8fd114b2040451f8a4d0c0a0c2a0eec0ab14fa0b4c0ca40ab832a08642cd81dd159a02ac38141dd832a1c0c0ee89af043200340ca873301aa2da4286851a843307744d79031032a2dd416e892f043a2da410a8acd180e2de210ac2230155077613481dc84271dc402f420384062b5423b81c2803305dc00c408185a6175202ec05d11d60b740de405d85a60202001c00300b902fe00180be815f000c0574079800601e2081c0030205083600182c28413000c7b740a1800602820e6c0030399081e00187b0840b000c340420380060dd20ffc0030a39020e001808283f7000c4d941f9800628e20fbc0030cfd07d6001865883e3000c5d141ef800628620f6c003141507a60018afc83cf000c4c941e580062e7a0f0c0031291076e0018aa283b3000c5c541d780062d720eac00314dd07460018b76839f000c53d41cb80062cd20e4c00316d9071e0018a20838b000c4db41c380062e420e0c003147906f60018a868373000c59d41b780062ed20dac00315a506be0018b12835b000c5a941ab80062a9a0d4c003169506960018b26833f000c597419d80062bc20cdc003129906660018b0a832b000c5bd419180062dca0c6c003139d05ce00189ac82db000c465415d80062ad20adc003159504a6001892c81df000c49040e780062452066c003128503260018b66817b000c58e40b580062a42059c74b212e0642053c0030ee90226094816902e636ea022c00300890206001883a80f703ec217830a80cf01ec04081a312a6019c24d8954810303bc033c00300ce17dc040847f017a1ef2040c07b00ce17dc0d1848912a5019e03d808100ce021e3068b7f0c910206066807b05de020424b87bd0002122c4ac408180f60bbc24e895480cf25dc0d18960808f011c46a8067093a2382023c04711b2000446b88d300ce124c470406780063c1c46782d311bd01465bf8f92808f12244694041800602d201cc041042900de314821700861904073401580061f6a007c59b034a07da002c13d1f41000e0078037000a17dc8748003002a17d2001c03900a2000c0338015010211fc495403980ce000c01c80051182005450940398b463c3401c800f0006019c00a8315125500de0078003006e019c0028919010e2474023891e810f000c0338037001e193c1a288bd00a2247a007c0050bee003c23e800f0006019c00a800509162492007c003002a019c4978005001d000e00285f708fe000c57480050bee0224043801500a2122c4d74087802a021a044cae9002a021c0288ae9134e00543f54003800a17dc01c8037014e022400a800305a204045214089806e00e400285f70112029e00a82d900f6265c24589af0c1a06ac39587bc8007000c002893c811300144ee894e808f00540d58eaa8073001423f85f6806f02040b68479002a13b401b8ae9007226944d7818d008e03244d4404782b6262201ccae9016500de00a8089006e13b401c8067002a011c5b2892b15920e8c1e88e951f821bc429f870b1b1d011e002865d002a06aa01cc015000a193c4a789ae806f13b420d8067002a001401b815d032a15e41a280a7134a25ec023844b0071065620d80151e1a01ec4d482b1054610fc01e8e56806f00547868037135d0636574807a82db120c040415d84d202ce00a8036808f00540028e3d0395005600285f7008e05b405980152382057424282d112cd05760b680b300ce122445d40c98c9e3bca059c047238202ca023c047019243c40028051053a122c54d40c9808e43c40b680150192122424589948193019c064404782ba00540c68047000a0f9432e82f71cc5011e00a816d032a06640cd80470202258a0cdc10114990666002829d00a225aa0cac2d1002a019c0b681950f9a01442448912832b001414e8051118106360b6800509d20144163416d800a0c744a7907d0a9a11741fb84610a9e017c130800515d20f9403385f702da461c1f08fb915a217ec3a9418989ea1a1a0b6c005022105760ae90f1002a04720aec015023a001417085f70f460f940338f250942112c2e891871f722b44397411d85d2))) (q (q (ReplayFast.packedGroup 6 0x17dc8b980bb0a5200946b8817719fd00960b7817119e5006e00c80f5004a193408f85e7044a006c0a2831f0205006e2fb85d10d26020c00d402d803e0732012c025230e3fd40128141027e05141c681850205009601680250bee006431487070ba2043c105808b075a11cc103402d889e009600c8107004a01a47804025804a006408380e307ee270408280711dba0e3c0ba8f74804b03d400c81071dfa0d342fb811d0ba100662258019028205ea00ccecd089500467bb81a4801b05a400c8cef02ce35ea003c11b006500160028fa3000e011407480df025e01240754007800a3e8c09c800d004a3ebc003814720ee0104140400783e600147658139004a3ebc13482010576003402080c30d7e19f435e868b000e3e8c016822b01be0042016c0f10016018466380f319910096002826904020aec006804101861afc33e80071f4604f412f8fa503e63b2c09c8025028a05241b3801104561aca008c0ad012a0042006c0051f4604f47d2800d004a052402b400d800a003410e81f31d963e8c31680d3024a015c06a812f213600d483d808f20ee13fc0164007800a3e8c12f821d02720d9c06f800700ae00e402083931ab200ec14f885500dd00ee2aa816123520432003c0051f4604f409c80df04be0d9c1c9821d013605241dc803b03be426c8bb86a10666014c7ca800680a7010404e4007801a0eb40b5818b06120e54268400583e6001405180e900a60164042800680b3001402980d300b1014e3848053082a02340298497000a015c04b80d3024618b4092870903e6028c032849d039602141c8802d062e0592046c0530bf200140c688f50ebe1be43b086db0ae218b4092805706fa02340d786190c36143406a83c9073e10241d0418d80a61c24032849704e5014e00f81b3036d00160c682db000a06ec384849703a100160dd8709035e07140d781bf0376063403284970a2e1434384813903de032412c82f30b0610ac0ca876d093a001435881cb0536183c0d8850900a616020e2c49705fe0bcc0f741bf837606bc38482ed05fe145424b81c8837701140db8045036709dc0e0418d803e1c24022818d092e05ca0cac5e10bce13ba0bdc133020505a600c816902f633a20abc1c308fe0652080c10102ae08620d7c01f03f100b6720802c808b168c022404b8b46012a075c0eb0059028e051802c801f003c01640d581aa00b2053c5a3014d061e0c3802c801b00340164007800e00b206dc0db0059057e0af802c805f168c01741ad837600b208ac115005906a62d187be834f06cc01641a58b9600b20c8c5a303fd05e634b802c82cb1b4c01641558b4614020a8ceb70059015e02b802c829f321c01641438d7600b209dc237005904c6192802c82572e0c0164125824a00b202dc05b0059048e8e8802c823f1c44016411d8b7a00b2087c5b9005903f62cd802c81eb166401640e98afa00b2072c5770059034e126802c81a30f7401640cf8b8e00b2065c5c5005903162e6802c808b011439640c3803e0b7a03fc0e500c900660bc8018801f01cc007405985ea048a016c01f0059012e2c4875d06020eda016c02d032212540d2402d805a00040ec8489034900b60d4849b034900ae0158df1060e390c016814900b201fc0a780e3009501fe09d8faf009741dc0b2402d805605540158df1060e390c01680bf01ea012c0368f951f5e0592025c12b03c637c4062826e805700ac05f802d028a1b746af814719a239a400f804b045a050c03f80c307320e6c73183711cc1030e0ce849702b501fe734837300fd012e015814500b2357c0a38cd11cd202fc067802d1d5e123c0fb8e4306f2367c1c98617141a1a341538d2c8057017c0a28d5f1cd200b40158023030a012c03fc40b1ccd00b603f8145005901fe6f883071c8606fc016cd5f017e01fc1388e430186443401640c3817e016400a807f01d208440aa407f80b2040c00f81731cd201fc23381c480ff007c081822d0005016600f903100b207e47214059817e40c40fe801f03c6030c0d380e902da47ac065807f00b21bfa061c2a101f902fe00f80bf045a020600180810002067c24d81ac817f02fc3c28df11d5e03440618d2d1cc602fc3c28df10096399c00f84ab078606ba05fc21f1c8502de1e883cf02b9024606987c480c302dc355404b823e3fdc223802d097e12f400080610562043c048805100960bda048c22d044e04741d38e69017e11b4048411f82621e02087c0610b9903b610385f68157125c0944081841201d6000800280632dfc0188644807f36cc0b78dca803f007c076822905ba020401f8075003e02ac24f890c80eb00fc16e8497092a043c48b404b81be403a01fc15100ea007c076800901020b6c01f895704e626242ca858f133d00fe00f8fd705c20204076825f000a04bc16d8009047601d401f804b023e183c0fd84770ece127c58241fb893e2aaa01fc081007e01d20a8c49700eb043c0fd8081003e043c05580ed001205447d1821d08da04d406f80eb00ea18c43af86f9098e10e4272822311de0854516897113e9088e65d8aee842b23bc0ac861c82a30b6c1ae410f81da08a400f40ed803e3c1c040836c81cb08547eb40a384a62d0a040c709003f020400f80a303ba127c35140a3892a125c25c408181020394097805e81030b4c16e80ed003e0b4c16e848b11ed) (ReplayFast.packedGroup 6 0x41bc04e811502bd002e003800903ea002c146800f02820bda007c00703ea002c14080090bee43b40078545024e12c2007c007001207d42fb8011012243b40058281051a001400784630a9a154c00984b107ce01cc8278077000e0a3c0d74013800e46e4424801a8023001c0fa800b05020014008812702f21152008c007001243b40fa800b05020a3400285f70962151400780db00d60bdc82780eb035e01da007c62b0bbe17941fb81d28017001c00481f5000a003c11580110016118c1fb81888017002c2fb400f8bee0224005cf9523521f12004c36d000f3c1c003801f000a004c23f820c800f001400c85f6800b007c003800b001e001431e82f7002a00a40048fe723c20dc41c4809f001a088405c80dd02aa012c15780c0802b001c1c98209001e0014003863d05ee0004010400f803a00140e7800b059e05ca005c0230016001c31e800505ee005c014800f0ac6133c00a876f05da163431080370a8e010401582bf1b8d008e003863d000a0bdc00b800d0043001c176863d0442008a005c00b03b600160028008802f005c00ec497000d005e00b800b03a1005e0048589013e044c02f400f8012003c286827f00160792007c007002a1dbc3858009001e090400b89ed12ea00a41a580bc802f002400380150ede1c2c0078241002e25d40144017800e00546b0876e802b43ac2458031038d003e00480070b1a005c29b853b0ace158c1e4802900aa3f9c03f80b500c6032409b83ea8017002400382ed08561dbc38591d30016003c182815900c6005c02a85670051003e00382ed08561db437c807d000e0bb400481590017001431e82ef0552009c08c827e8013001c004801f0016011c0f0801502da1e0c0078128802b0aa4875876d0df21ac4176821b086a41b407781b1190214346de80cc801f007c005849501cd002e16c801f0012001c31e849f00061e0c0f34009803e0024003800b000e0bb431e822105ee017405f817f004237c2005c001041100260038009092e007c0e7400985a2007c0554007800e01140048087001a007c0e684910419002600380250bed001e00f802f006a00b41e484c9005e001c00580330486003c00e819a800f00d400a80090052003c006825f03ba001c7d1821d026a0f840c981f0801300d400a820504be00240034035838600b41e7819e806700bc005824312ea066a016c081002a00b43c18156805b02040e1817f006a00bc17b8e63210e37c200ac015005a0b3c0334015806600b400f8015022e021c0e7849103a9005600f81bd08fe00540e7403380f200b600f81ba801f00a401683d10946003c110917b04063a32016c00f038601d4007800d0141003e016917b005a00e4019800f007a03b40208e8a807300b4019803903ae12140e54039805a00cc248847f037100b6016800d041900b60198491005900de1bf8381033100ce0208f928053007c01481b509120572014c01f0052067400c8045001a056c0438491061500a6014800d092e07ea014c48b1475008e8bd80231cc5009e05a82c10355008e05b8190803707d4065400f801e470400d4021a30e00ca00dc00f1fa6003c1e485e521da17dc08881472122006c322400f80260114058800f02661d2405383d1079e0b540ae400f80260114058800f05a60642007c013008a02c401e83d1079e06a40ae843b07e634842398caf0ebe054c014400d8002003402f802721ca003c01b8039004645cc010803b0bf6063c07e89be807709841f0828f01250086081800f806e003402f802322e6009c0c08d9702821e0c28f804d0042439423080bb0426003c25f84c1035e02cc6aa8fc3032e03ec03d847703d1003e0c3800f00b500de384800d0082017c0119173004e060401d8105006d00ee17b8039801a060402f80190dbe01445bf80d9007a130c0a2810304c20f8407b81a1014a058a01bc5031a5a05dc6cf400d8002017c011803700720034054806d018e1144262400d806e0a0401b82170282003201cc05f004601a4054821702820a04006cb7f05ee003201bc05f004e042a01ac2ed05d20702018c497093a07bc00081ec805317dc014847f03d500a6009801b1d5617da00ac013008a040400a402580823aaa00dc1f50082004a00cc2290032060c09d801b029606045bf801301ea00a401280d1035a04c2012c02504320c2c05781a3092227aa014c0190276006c0a2812116fe00fa00dc01b003206045bf814f009e179c0a8831f0029009623b846b0419006e00c818100362dfc07a8143004a033c072815f013900965bf80f5028600640c18181034e430c00d8b7f0139006e5bf813b0fe245b4062401982762dfc00984c71d42006400d80e1141a0a0200dcb7f098e006409d8ea1045a085c096822b02f2114200cc13b16fe131c750812b045a18a400c821704560044092814c80332dfc09d84c71d42083c264401381ea004c5bf803102760064263879101b23a841c6817d09923e5401486c50316103c1d6401981ea004c20385e701b2051418f86df0205004e07a801b004a004c2fb80190c5200dc13189f3035e0ac42a6803501f2082c07f40378036009487685f7003200e410b91c70212151425880f9006e06ba01cc01b004a17dc00c84611eee1742009cfa70026035c02140359b8612b46db40258036006422f846121da3b341ff838f21ca)) (q (ReplayFast.packedGroup 1 0x1400680088007001c0014009800e0262002c0090016001476680070311001600381f5000a050409f8145028e1d1402f810304c20f840c28ff70342) (ReplayFast.packedGroup 0 0x7003e00140008002800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26810 : (runProg 6 (evenMask 217) (s26810,get4 s26810 0) p26810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h47 h58 h64 h78 h87 h91 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26810 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4488,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5463 u91 91) u103 103),Z1076,Z1076⟩,⟨(R u42 Z2137 42),Z6118,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z3010 57),Z7481,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4678,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1335 u94 94),Z5567,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u47 Z2406 47),(R Z6519 u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3380,Z7825,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z512 15),Z5132,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1612 32),(R Z5725 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,(R Z6928 u110 110),Z2649,Z2649⟩,Z3738⟩,⟨⟨(R u78 Z797 78),Z5359,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1879 53),(R Z5840 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),Z7197,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4528 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1156 87),(R Z5492 u91 91),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u47 Z2196 47),Z6226,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7639 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z277,Z4714,Z277,Z277⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨(R u47 Z2422 47),Z6634,(R u47 Z2422 47),(R u47 Z2422 47)⟩,Z3498⟩,⟨⟨(R u68 Z574 68),Z5163,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u42 Z1726 42),(R Z5745 u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2689,Z6984,Z2689,Z2689⟩,Z3784⟩,⟨⟨Z899,Z5389,Z899,Z899⟩,⟨Z1948,(R Z5861 u124 124),Z1948,Z1948⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7267,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z4266⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4604,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,Z5523,Z1182,Z1182⟩,⟨(R u42 Z2254 42),Z6330,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3244,(R Z7701 u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z361 68),Z5081,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1473,Z5680,Z1473,Z1473⟩,⟨Z2500,Z6719,Z2500,Z2500⟩,Z3613⟩,⟨⟨(R u78 Z635 78),Z5183,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1789,(R Z5804 u124 124),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z7036 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3839⟩,⟨⟨(R u87 Z956 87),Z5407,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u47 Z1985 47),Z5974,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2904,(R Z7342 u64 64),Z2904,Z2904⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4642,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1270 121),(R Z5541 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6434 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3317,(R Z7775 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z5101 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5698,Z1553,Z1553⟩,⟨(R Z2581 u58 58),Z6884,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3689⟩,⟨⟨(R u15 Z711 15),(R Z5326 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1834 4),Z5823,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R Z7151 u64 64),Z2753,Z2753⟩,Z3877⟩,⟨⟨(R u68 Z1012 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2073,Z6050,Z2073,Z2073⟩,⟨(R u121 Z2934 121),Z7439,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4498,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5478 u91 91) u124 124),Z1088,Z1088⟩,⟨(R u42 Z2147 42),Z6146,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z3015 57),Z7514,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4684 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1339 u94 94),Z5571,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6570,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3413,(R Z7833 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5137,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5729 u103 103) u124 124),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2663,Z6937,Z2663,Z2663⟩,Z3754⟩,⟨⟨(R u1 Z817 1),(R Z5365 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1905 117),Z5845,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),(R Z7226 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4539 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1162 87),(R (R Z5496 u91 91) u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2230,Z6266,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7662,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4722 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u32 Z1401 32),(R Z5654 u103 103),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u47 Z2458 47),(R Z6658 u110 110),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3546⟩,⟨⟨(R u68 Z583 68),Z5168,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1750,(R Z5749 u103 103),Z1750,Z1750⟩,⟨Z2705,(R Z6991 u64 64),Z2705,Z2705⟩,Z3799⟩,⟨⟨Z913,Z5393,Z913,Z913⟩,⟨Z1957,(R Z5866 u124 124),Z1957,Z1957⟩,⟨Z2878,(R Z7279 u110 110),Z2878,Z2878⟩,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4614,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1205 u23 23),Z5527,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2275,Z6350,Z2275,Z2275⟩,⟨(R Z3260 u111 111),(R Z7711 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z371 68),(R Z5085 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u94 94),(R Z5684 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6763 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3635⟩,⟨⟨(R u78 Z683 78),(R Z5190 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1813 u103 103),(R Z5811 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2737 117),Z7071,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3859⟩,⟨⟨(R u4 Z978 4),Z5414,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨Z2908,(R Z7387 u64 64),Z2908,Z2908⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4648,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1288,Z5554,Z1288,Z1288⟩,⟨Z2351,Z6474,Z2351,Z2351⟩,⟨Z3339,(R (R Z7793 u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),Z5107,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5703,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2601,Z6902,Z2601,Z2601⟩,Z3696⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5332,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u68 Z1848 68),Z5827,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R (R Z7169 u64 64) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3881⟩,⟨⟨(R u53 Z1030 53),(R Z5445 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2079 u103 103),Z6070,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2939 121),Z7455,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4410 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z5482 u91 91),Z1114,Z1114⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6166 u64 64),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3060,Z7541,Z3060,Z3060⟩⟩,⟨⟨(R Z250 u14 14),Z4696,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,Z5575,Z1349,Z1349⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6602,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3422,(R (R Z7851 u64 64) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z551 4),(R Z5144 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1680,(R (R Z5735 u103 103) u124 124),Z1680,Z1680⟩,⟨Z2668,(R Z6942 u110 110),Z2668,Z2668⟩,Z3762⟩,⟨⟨Z859,(R (R Z5370 u103 103) u124 124),Z859,Z859⟩,⟨(R Z1919 u103 103),Z5852,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2817 53),Z7236,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4174⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4546 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1172 87),(R (R Z5500 u91 91) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2238 u111 111),Z6294,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z7677 u64 64),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4730,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5658 u103 103),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2465,(R Z6674 u110 110),Z2465,Z2465⟩,Z3575⟩,⟨⟨(R u68 Z590 68),Z5172,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1763 u106 106),Z5792,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2716 u124 124),(R Z7018 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3826⟩,⟨⟨Z917,Z5397,Z917,Z917⟩,⟨(R Z1972 u110 110),(R Z5870 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2884 u64 64),(R Z7286 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4310⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4624,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1218 87),Z5531,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6378,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3293,(R Z7719 u110 110),Z3293,Z3293⟩⟩,⟨⟨(R u68 Z378 68),(R Z5090 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5689,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6855 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3645⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5315 u91 91),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1817 u103 103),(R Z5815 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z7107,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3863⟩,⟨⟨(R u4 Z986 4),(R Z5419 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z7423,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4664 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1300 30),Z5558,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u42 Z2359 42),Z6498,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3353,(R Z7807 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u42 Z450 42),Z5111,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u15 Z1569 15),Z5707,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2608,Z6909,Z2608,Z2608⟩,Z3712⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5336,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1857 68),(R Z5832 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z7183,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3931 u103 103)⟩,⟨⟨(R u117 Z1056 117),(R Z5449 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,(R Z6086 u110 110),Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R Z7460 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4519 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R Z5486 u91 91),Z1125,Z1125⟩,⟨(R (R u42 Z2162 42) u58 58),Z6206,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7629 u64 64) u110 110),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4707,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1361,Z5579,Z1361,Z1361⟩,⟨(R u47 Z2418 47),Z6622,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3489⟩,⟨⟨(R u4 Z561 4),Z5158,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R Z5739 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6964,Z2680,Z2680⟩,Z3778⟩,⟨⟨Z888,Z5383,Z888,Z888⟩,⟨Z1939,Z5856,Z1939,Z1939⟩,⟨(R u117 Z2834 117),Z7241,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4592,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1178 87),(R (R Z5506 u91 91) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7684 u64 64) u110 110),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u4 Z347 4),Z5076,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5675,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2480 u64 64),(R Z6694 u110 110),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3593⟩,⟨⟨(R u78 Z631 78),Z5177,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1777,Z5798,Z1777,Z1777⟩,⟨(R u53 Z2724 53),(R Z7026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩,⟨⟨(R Z940 u23 23),Z5402,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1976 u110 110),Z5954,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2899,Z7298,Z2899,Z2899⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4634,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1239 57),(R Z5537 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2299 47),Z6414,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7728 u110 110),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5095 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5694,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6874 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3674⟩,⟨⟨(R u15 Z707 15),(R Z5320 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1827 4),Z5819,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7124 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3873⟩,⟨⟨(R u68 Z1004 68),(R Z5424 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2067,Z6034,Z2067,Z2067⟩,⟨(R u121 Z2930 121),(R Z7433 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4388⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4671,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1316,(R Z5563 u124 124),Z1316,Z1316⟩,⟨(R u47 Z2402 47),Z6514,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3373,(R Z7817 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z490 u106 106),(R Z5127 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5721 u103 103),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2634,(R Z6916 u64 64),Z2634,Z2634⟩,Z3732⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5352 u103 103),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u68 Z1863 68),(R Z5836 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),Z7191,(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5458 u91 91) u103 103),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u121 Z2123 121),Z6102,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),Z7474,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4470 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4490,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1077,(R Z5474 u91 91),Z1077,Z1077⟩,⟨(R u42 Z2138 42),Z6126,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3012 57),(R Z7482 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4680,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1336 u94 94),Z5568,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u47 Z2407 47),(R Z6529 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3382,(R Z7826 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z517,Z5134,Z517,Z517⟩,⟨(R u32 Z1614 32),(R Z5726 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2659,(R Z6931 u64 64),Z2659,Z2659⟩,Z3739⟩,⟨⟨(R u78 Z799 78),Z5361,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1885 53),Z5841,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z7198 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4535 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1157 87),(R Z5493 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2198,Z6234,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7641,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z290 15),Z4716,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1395 32),(R Z5584 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2454,(R Z6638 u110 110),Z2454,Z2454⟩,Z3500⟩,⟨⟨(R u68 Z577 68),Z5164,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u42 Z1729 42),(R Z5746 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2690,Z6985,Z2690,Z2690⟩,Z3787⟩,⟨⟨Z901,Z5390,Z901,Z901⟩,⟨Z1949,Z5862,Z1949,Z1949⟩,⟨Z2859,(R Z7268 u110 110),Z2859,Z2859⟩,Z4288⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4608,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1197 32),Z5524,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2258 42),(R Z6334 u110 110),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3246,(R Z7704 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z365 68),Z5082,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1485,Z5681,Z1485,Z1485⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6730 u64 64),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3619⟩,⟨⟨(R Z651 u79 79),Z5185,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1790,Z5805,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z7038,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3840⟩,⟨⟨(R Z967 u91 91),Z5408,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u47 Z1986 47),Z5978,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2905,Z7348,Z2905,Z2905⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4644,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1271 121),Z5551,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),(R Z6446 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3323,(R Z7786 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),Z5103,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1554 32),(R Z5699 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2582 u58 58),Z6886,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3690⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5328,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u4 Z1836 4),Z5824,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R Z7157 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3878⟩,⟨⟨(R u68 Z1013 68),(R Z5429 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2076,Z6054,Z2076,Z2076⟩,⟨(R u121 Z2936 121),(R Z7440 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4500,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 Z1090 30),(R Z5479 u91 91),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u42 Z2149 42),Z6150,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z3036 121),(R Z7518 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z225,Z4688,Z225,Z225⟩,⟨(R Z1340 u94 94),Z5572,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6578,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3415,(R Z7836 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5139 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1623 32),(R Z5730 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,Z6938,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u1 Z819 1),(R Z5366 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1907 117),Z5848,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),Z7227,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4540 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1163 87),(R Z5497 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2235,Z6270,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7663 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z334,(R Z4724 u124 124),Z334,Z334⟩,⟨(R u32 Z1407 32),(R Z5655 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u47 Z2459 47),Z6666,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3563⟩,⟨⟨(R u68 Z586 68),(R Z5169 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1760 u106 106),(R (R Z5750 u103 103) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2713 u124 124),Z7003,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3801⟩,⟨⟨Z914,(R Z5394 u124 124),Z914,Z914⟩,⟨Z1963,(R Z5867 u124 124),Z1963,Z1963⟩,⟨(R Z2880 u64 64),(R Z7282 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4616,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1209 87),Z5528,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6358,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3261 u111 111),Z7712,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u68 Z372 68),Z5086,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u94 94),Z5685,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2506 u110 110),(R Z6792 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3639⟩,⟨⟨(R u78 Z689 78),(R Z5191 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1814 u103 103),Z5812,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2738 117),(R Z7081 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3860⟩,⟨⟨(R u4 Z980 4),(R Z5415 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨Z2909,(R (R Z7394 u64 64) u110 110),Z2909,Z2909⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4652,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1291,Z5555,Z1291,Z1291⟩,⟨(R u42 Z2353 42),(R Z6478 u110 110),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3341,(R Z7796 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z5108,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1560 32),Z5704,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2602,Z6905,Z2602,Z2602⟩,Z3707⟩,⟨⟨(R u15 Z716 15),Z5333,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1851 68),Z5828,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z7172 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3882⟩,⟨⟨(R u53 Z1032 53),(R Z5446 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2080 u103 103),Z6074,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2942 121),Z7456,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5483 u91 91),Z1121,Z1121⟩,⟨(R (R u42 Z2159 42) u58 58),Z6174,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨Z3062,(R Z7577 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R Z253 u14 14),(R Z4700 u124 124),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1350,Z5576,Z1350,Z1350⟩,⟨(R u47 Z2415 47),Z6606,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3424⟩,⟨⟨(R u4 Z555 4),(R (R Z5145 u103 103) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),(R Z5736 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6944,Z2669,Z2669⟩,Z3763⟩,⟨⟨Z864,(R Z5371 u103 103),Z864,Z864⟩,⟨Z1924,Z5853,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R Z7237 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4548 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1175 87),(R Z5501 u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2239,Z6298,Z2239,Z2239⟩,⟨(R Z3205 u110 110),(R Z7678 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z341 4),Z4732,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5660 u103 103) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2467,Z6682,Z2467,Z2467⟩,Z3581⟩,⟨⟨(R u68 Z592 68),Z5174,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1764 u106 106),(R Z5793 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2717 u124 124),(R Z7021 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3827⟩,⟨⟨Z926,Z5399,Z926,Z926⟩,⟨Z1973,Z5871,Z1973,Z1973⟩,⟨(R Z2885 u64 64),(R (R Z7289 u64 64) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4312⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4626,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1224,(R Z5534 u103 103),Z1224,Z1224⟩,⟨(R Z2293 u124 124),Z6382,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3298,(R Z7723 u110 110),Z3298,Z3298⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5091 u91 91) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5691,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6858,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3649⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5316 u91 91) u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7117 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3864⟩,⟨⟨(R u4 Z990 4),(R (R Z5420 u91 91) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2052,(R Z6014 u110 110),Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z7425,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4376⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4666,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,Z5559,Z1302,Z1302⟩,⟨(R u42 Z2360 42),Z6499,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3355,(R Z7808 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R Z461 u14 14),(R Z5112 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u15 Z1572 15),(R Z5717 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2609,Z6912,Z2609,Z2609⟩,Z3713⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5337 u124 124),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u68 Z1859 68),Z5833,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z7184 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3966⟩,⟨⟨(R u117 Z1058 117),(R Z5452 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6094,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2977 121),(R Z7467 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4520 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),(R Z5487 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z6213,Z2189,Z2189⟩,⟨(R (R Z3075 u58 58) u64 64),Z7634,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4708,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1363,Z5580,Z1363,Z1363⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6626 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3491⟩,⟨⟨(R u4 Z563 4),Z5159,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1703 65),(R (R Z5740 u103 103) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,(R Z6970 u64 64),Z2681,Z2681⟩,Z3780⟩,⟨⟨Z892,Z5386,Z892,Z892⟩,⟨Z1942,Z5858,Z1942,Z1942⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7243,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4594,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1179 87),(R (R Z5507 u91 91) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u42 Z2243 42),Z6318,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7687 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5077 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,Z5676,Z1447,Z1447⟩,⟨Z2497,(R (R Z6697 u64 64) u110 110),Z2497,Z2497⟩,Z3596⟩,⟨⟨(R u78 Z632 78),(R Z5180 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1782,Z5800,Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z7027 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3833⟩,⟨⟨Z941,Z5403,Z941,Z941⟩,⟨(R u47 Z1979 47),Z5962,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨Z2901,(R Z7306 u64 64),Z2901,Z2901⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4636,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1242 57),(R Z5538 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,Z6418,Z2320,Z2320⟩,⟨(R Z3314 u96 96),(R (R Z7729 u64 64) u110 110),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5096 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5695 u124 124),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u15 Z708 15),(R Z5321 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1828 4),(R Z5820 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z7126,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3874⟩,⟨⟨(R u68 Z1006 68),(R Z5425 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2068,Z6038,Z2068,Z2068⟩,⟨(R u121 Z2931 121),Z7435,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4390⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4672,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1328,Z5564,Z1328,Z1328⟩,⟨(R u47 Z2403 47),Z6515,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3375,(R Z7819 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z493,Z5129,Z493,Z493⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5722 u103 103) u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2635,Z6917,Z2635,Z2635⟩,Z3733⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5355,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u68 Z1864 68),Z5837,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),Z7193,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4132 u91 91)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5460 u91 91) u103 103),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u121 Z2125 121),Z6106,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),(R Z7475 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4472 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4492,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1082,(R Z5475 u91 91),Z1082,Z1082⟩,⟨(R u42 Z2141 42),Z6138,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z3013 57),(R (R Z7485 u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4682 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1337 u94 94),(R Z5569 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6530 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3384,(R (R Z7829 u64 64) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5135 u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5727 u103 103),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2660,Z6934,Z2660,Z2660⟩,Z3741⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5362,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u53 Z1887 53),Z5842,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2787 117),Z7200,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4536 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1160 87),(R Z5494 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u47 Z2207 47),Z6246,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z296 15),Z4718,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1398,(R Z5585 u124 124),Z1398,Z1398⟩,⟨(R u47 Z2455 47),Z6646,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3505⟩,⟨⟨(R u68 Z580 68),Z5165,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,(R (R Z5747 u103 103) u124 124),Z1735,Z1735⟩,⟨Z2693,Z6986,Z2693,Z2693⟩,Z3789⟩,⟨⟨Z908,Z5391,Z908,Z908⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,⟨Z2866,(R Z7274 u110 110),Z2866,Z2866⟩,Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4610 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1200 32),Z5525,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2267,Z6342,Z2267,Z2267⟩,⟨(R Z3258 u111 111),Z7707,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z366 68),Z5083,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u94 94),Z5682,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6737,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3620⟩,⟨⟨(R u78 Z679 78),Z5188,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1799,Z5806,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z7048,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3854⟩,⟨⟨(R u4 Z973 4),Z5410,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z1995 47),Z5982,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2906,(R Z7352 u64 64),Z2906,Z2906⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4646,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1279 121),Z5552,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u111 111),Z6450,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3331,(R Z7787 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z427 65),(R Z5104 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5701,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2585 u58 58),(R Z6900 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3691⟩,⟨⟨(R u15 Z713 15),(R Z5329 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1837 4),(R Z5825 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),(R Z7162 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3879⟩,⟨⟨(R u68 Z1015 68),(R Z5430 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2077 u103 103),Z6058,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2937 121),Z7442,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4502 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1093 30),(R Z5480 u91 91),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u42 Z2151 42),(R Z6154 u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z3037 121),Z7520,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z228,Z4690,Z228,Z228⟩,⟨Z1343,Z5573,Z1343,Z1343⟩,⟨(R u47 Z2412 47),(R Z6585 u110 110),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3417,(R (R Z7839 u64 64) u110 110),Z3417,Z3417⟩⟩,⟨⟨Z546,(R Z5140 u103 103),Z546,Z546⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5731 u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2666,Z6940,Z2666,Z2666⟩,Z3760⟩,⟨⟨(R u65 Z840 65),(R Z5367 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),(R Z5850 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),Z7233,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4542 u103 103) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1164 87),(R Z5498 u91 91),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2236 u111 111),Z6274,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4726 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,(R Z5656 u103 103),Z1418,Z1418⟩,⟨(R u47 Z2461 47),(R Z6670 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3572⟩,⟨⟨(R u68 Z587 68),Z5170,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,(R (R Z5751 u103 103) u124 124),Z1761,Z1761⟩,⟨(R Z2714 u124 124),(R Z7008 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3806⟩,⟨⟨Z915,Z5395,Z915,Z915⟩,⟨Z1966,Z5868,Z1966,Z1966⟩,⟨(R Z2881 u64 64),(R Z7283 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4619,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1212 87),(R Z5529 u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2290 u106 106),Z6370,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3263 u111 111),Z7713,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u68 Z373 68),Z5087,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1499,Z5686,Z1499,Z1499⟩,⟨Z2507,(R Z6828 u64 64),Z2507,Z2507⟩,Z3642⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5192,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7093,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3861⟩,⟨⟨(R u4 Z982 4),(R Z5416 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2033,Z6002,Z2033,Z2033⟩,⟨Z2910,(R Z7397 u64 64),Z2910,Z2910⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4656,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1296,(R Z5556 u124 124),Z1296,Z1296⟩,⟨(R u42 Z2354 42),(R Z6490 u64 64),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3351,Z7801,Z3351,Z3351⟩⟩,⟨⟨Z436,Z5109,Z436,Z436⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5705 u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2606,Z6906,Z2606,Z2606⟩,Z3708⟩,⟨⟨(R u15 Z717 15),Z5334,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1853 68),Z5830,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z7173,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3883⟩,⟨⟨(R Z1044 u23 23),(R Z5447 u91 91),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2081 u103 103),Z6078,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2943 121),(R Z7457 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),(R Z5484 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6198,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3072,(R Z7608 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R Z254 u14 14),Z4704,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1355,Z5577,Z1355,Z1355⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6610,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3430⟩,⟨⟨(R u4 Z557 4),(R Z5146 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1692 65),(R Z5737 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z6945 u64 64),Z2671,Z2671⟩,Z3775⟩,⟨⟨Z882,(R Z5372 u103 103),Z882,Z882⟩,⟨Z1935,(R Z5854 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2820 53),Z7239,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4551 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1176 87),(R Z5504 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2240 u111 111),Z6302,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3206 u94 94),(R Z7681 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5073 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5661 u103 103),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2469,(R Z6685 u64 64),Z2469,Z2469⟩,Z3585⟩,⟨⟨Z599,(R Z5175 u124 124),Z599,Z599⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,⟨(R Z2718 u124 124),(R Z7023 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3828⟩,⟨⟨Z932,(R Z5400 u124 124),Z932,Z932⟩,⟨(R Z1974 u110 110),(R Z5872 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2893,(R Z7292 u64 64),Z2893,Z2893⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4628,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1234 u96 96),(R Z5535 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6386 u110 110),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3304,Z7725,Z3304,Z3304⟩⟩,⟨⟨Z387,(R Z5093 u91 91),Z387,Z387⟩,⟨(R u30 Z1507 30),Z5692,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6862 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3651⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5318 u91 91),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1822 4),Z5817,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7120,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3866⟩,⟨⟨(R u68 Z999 68),(R Z5422 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2055,Z6022,Z2055,Z2055⟩,⟨(R u57 Z2928 57),Z7429,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4668,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 Z1305 30),Z5560,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2362,Z6502,Z2362,Z2362⟩,⟨Z3357,(R Z7811 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z472 78),Z5113,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1594 87),(R Z5718 u103 103),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2611,(R Z6913 u110 110),Z2611,Z2611⟩,Z3726⟩,⟨⟨(R u15 Z722 15),Z5338,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1860 68),Z5834,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),(R Z7187 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4126⟩,⟨⟨(R u117 Z1059 117),(R Z5453 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6098 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2979 121),(R Z7470 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4522 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),(R Z5488 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2193,Z6214,Z2193,Z2193⟩,⟨(R (R Z3078 u58 58) u64 64),Z7635,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4710 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1364,(R Z5581 u124 124),Z1364,Z1364⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6630,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3493⟩,⟨⟨(R u4 Z564 4),Z5161,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1712,(R Z5741 u103 103),Z1712,Z1712⟩,⟨Z2683,(R Z6978 u110 110),Z2683,Z2683⟩,Z3782⟩,⟨⟨Z895,(R Z5387 u124 124),Z895,Z895⟩,⟨Z1945,Z5859,Z1945,Z1945⟩,⟨(R u117 Z2843 117),(R Z7247 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4596,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1180 87),(R Z5508 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u42 Z2245 42),Z6322,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3211,Z7697,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z352 4),Z5079,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1450 30),(R Z5677 u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2498,(R (R Z6698 u64 64) u110 110),Z2498,Z2498⟩,Z3601⟩,⟨⟨(R u78 Z633 78),Z5181,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1787,Z5801,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z7030 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3835⟩,⟨⟨(R u87 Z944 87),Z5404,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u47 Z1982 47),Z5966,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2902,Z7332,Z2902,Z2902⟩,(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4638 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1248 57),(R (R Z5539 u103 103) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6426,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7732 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5098 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5696,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2560,(R (R Z6880 u64 64) u110 110),Z2560,Z2560⟩,Z3677⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5323 u91 91),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u4 Z1831 4),Z5821,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7127 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3875⟩,⟨⟨(R u68 Z1008 68),(R Z5426 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2070,Z6042,Z2070,Z2070⟩,⟨(R u121 Z2932 121),Z7436,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1330,Z5565,Z1330,Z1330⟩,⟨(R u47 Z2404 47),(R Z6517 u110 110),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3376,Z7821,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z499 15),Z5130,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5723 u103 103),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2645,Z6923,Z2645,Z2645⟩,Z3735⟩,⟨⟨Z758,Z5356,Z758,Z758⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R u117 Z2783 117),Z7194,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4134⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z6110,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),(R Z7478 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1087 30),(R Z5477 u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u42 Z2145 42),Z6142,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3014 57),(R Z7488 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4683 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1338,Z5570,Z1338,Z1338⟩,⟨(R u47 Z2409 47),(R Z6531 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3412,(R Z7832 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z543 u91 91),Z5136,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5728 u103 103),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2661,Z6935,Z2661,Z2661⟩,Z3753⟩,⟨⟨(R u1 Z814 1),(R Z5364 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z5843,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R Z7201 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4148 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4538 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1161 87),(R Z5495 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z304 u23 23),Z4720,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u32 Z1400 32),Z5586,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 Z2456 47),Z6654,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3517⟩,⟨⟨(R u68 Z581 68),Z5166,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1744,(R Z5748 u103 103),Z1744,Z1744⟩,⟨Z2704,(R Z6988 u110 110),Z2704,Z2704⟩,Z3797⟩,⟨⟨Z911,Z5392,Z911,Z911⟩,⟨Z1954,Z5865,Z1954,Z1954⟩,⟨Z2869,(R Z7277 u64 64),Z2869,Z2869⟩,Z4298⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4612 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1202 32),Z5526,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2273,(R Z6346 u64 64),Z2273,Z2273⟩,⟨Z3259,(R Z7708 u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z367 68),Z5084,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u94 94),Z5683,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6747 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3629⟩,⟨⟨(R u78 Z680 78),Z5189,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1805,Z5809,Z1805,Z1805⟩,⟨(R u53 Z2736 53),(R Z7052 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3858⟩,⟨⟨(R u4 Z976 4),Z5413,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2000,Z5985,Z2000,Z2000⟩,⟨Z2907,(R Z7369 u64 64),Z2907,Z2907⟩,(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4647,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1280 121),Z5553,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2349 42),Z6462,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3337,(R Z7790 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),Z5106,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1557 32),(R Z5702 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2600,Z6901,Z2600,Z2600⟩,Z3692⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5331,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u4 Z1838 4),Z5826,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),(R Z7166 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3880⟩,⟨⟨(R u68 Z1016 68),(R (R Z5443 u91 91) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2078 u103 103),Z6066,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2938 121),(R Z7443 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4504 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R Z5481 u91 91),Z1108,Z1108⟩,⟨(R u42 Z2154 42),Z6162,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z3039 121),(R Z7538 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4692,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1346,(R Z5574 u124 124),Z1346,Z1346⟩,⟨(R u47 Z2413 47),(R Z6598 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3420,(R (R Z7845 u64 64) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z548 4),(R Z5142 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),(R Z5732 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6941,Z2667,Z2667⟩,Z3761⟩,⟨⟨(R u65 Z843 65),(R Z5369 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1917 117),(R Z5851 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),(R Z7234 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4544 u103 103) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1169 87),(R Z5499 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2237 u111 111),(R Z6278 u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,(R Z7672 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z339 4),(R Z4728 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5657 u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2463 47),(R Z6673 u110 110),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3574⟩,⟨⟨(R u68 Z589 68),Z5171,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1762 u106 106),(R Z5752 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,(R Z7015 u64 64),Z2715,Z2715⟩,Z3823⟩,⟨⟨Z916,Z5396,Z916,Z916⟩,⟨(R Z1971 u110 110),(R Z5869 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2883 u64 64),Z7285,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4308⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4620,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1215 87),Z5530,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6374,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3292,Z7718,Z3292,Z3292⟩⟩,⟨⟨(R u68 Z377 68),(R Z5088 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5687,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6831,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3644⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5313 u91 91),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R Z1816 u103 103),(R Z5814 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),(R Z7106 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3862⟩,⟨⟨(R u4 Z984 4),Z5417,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨Z2911,(R Z7422 u64 64),Z2911,Z2911⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4662 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u30 Z1299 30),Z5557,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2356,Z6497,Z2356,Z2356⟩,⟨Z3352,(R Z7804 u110 110),Z3352,Z3352⟩⟩,⟨⟨Z440,Z5110,Z440,Z440⟩,⟨Z1566,(R Z5706 u124 124),Z1566,Z1566⟩,⟨Z2607,Z6908,Z2607,Z2607⟩,Z3710⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5335,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1854 68),Z5831,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z7179,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3884⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5448 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2082,Z6082,Z2082,Z2082⟩,⟨(R u121 Z2944 121),Z7459,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u94 94),(R (R Z5485 u91 91) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6202,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7626 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z4705,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1358,(R Z5578 u124 124),Z1358,Z1358⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z6614 u110 110),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3488⟩,⟨⟨(R u4 Z560 4),(R Z5147 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R Z5738 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,(R Z6958 u64 64),Z2677,Z2677⟩,Z3776⟩,⟨⟨Z885,Z5382,Z885,Z885⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R u117 Z2833 117),Z7240,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4184⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4552 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1177 87),(R Z5505 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2241 u111 111),Z6306,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7683 u110 110),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u4 Z346 4),Z5074,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5662 u103 103),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2472,(R Z6686 u64 64),Z2472,Z2472⟩,Z3591⟩,⟨⟨(R u15 Z615 15),Z5176,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1771,Z5795,Z1771,Z1771⟩,⟨(R u53 Z2721 53),Z7025,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3829⟩,⟨⟨(R Z938 u23 23),Z5401,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1975 u110 110),Z5923,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2895,Z7296,Z2895,Z2895⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4632,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z5536 u103 103),Z1235,Z1235⟩,⟨Z2295,(R Z6398 u64 64),Z2295,Z2295⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7726 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5094 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1509 30),Z5693,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩,⟨⟨(R u15 Z706 15),(R Z5319 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1825 4),Z5818,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7123,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3868⟩,⟨⟨(R u68 Z1002 68),(R Z5423 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2056,Z6030,Z2056,Z2056⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7430 u110 110),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩,Z4386⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4670,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1312 u58 58),Z5562,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u42 Z2365 42),Z6513,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3372,(R (R Z7814 u64 64) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z478 78),Z5114,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5719 u103 103),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2623,Z6915,Z2623,Z2623⟩,Z3729⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5339,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1862 68),(R Z5835 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),Z7190,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4128⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5456 u91 91) u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u121 Z2121 121),(R Z6100 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),(R Z7473 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4524 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R Z5490 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u47 Z2194 47),(R Z6218 u110 110),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7638,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4712 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1366,Z5582,Z1366,Z1366⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6633,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3495⟩,⟨⟨(R u4 Z566 4),(R Z5162 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u42 Z1720 42),(R Z5742 u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2684,(R Z6981 u64 64),Z2684,Z2684⟩,Z3783⟩,⟨⟨Z897,Z5388,Z897,Z897⟩,⟨Z1947,(R Z5860 u124 124),Z1947,Z1947⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7264 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z4260⟩⟩,⟨⟨⟨Z88,Z4600,Z88,Z88⟩,⟨(R u87 Z1181 87),(R Z5521 u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2248,Z6326,Z2248,Z2248⟩,⟨(R Z3233 u64 64),Z7699,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z5080,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1455 30),Z5679,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2499,(R Z6710 u64 64),Z2499,Z2499⟩,Z3602⟩,⟨⟨(R u78 Z634 78),Z5182,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1788,Z5802,Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3837⟩,⟨⟨(R u87 Z950 87),Z5406,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1984,Z5970,Z1984,Z1984⟩,⟨Z2903,(R Z7339 u110 110),Z2903,Z2903⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4640 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1268 121),(R Z5540 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6430,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7774,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5100 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5697,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨Z2576,(R Z6883 u64 64),Z2576,Z2576⟩,Z3684⟩,⟨⟨(R u15 Z710 15),(R Z5325 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1833 4),Z5822,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7144 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3876⟩,⟨⟨(R u68 Z1010 68),(R Z5427 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2071,Z6046,Z2071,Z2071⟩,⟨(R u121 Z2933 121),Z7438,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4676,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1334,Z5566,Z1334,Z1334⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z6518 u110 110),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3378,(R Z7822 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z505 15),Z5131,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1611 32),(R Z5724 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2648,Z6927,Z2648,Z2648⟩,Z3737⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5357,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u53 Z1874 53),Z5839,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),Z7196,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4136⟩,⟨⟨(R u117 Z1069 117),(R (R Z5462 u91 91) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3003 57),(R Z7479 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26810 ok26810)
