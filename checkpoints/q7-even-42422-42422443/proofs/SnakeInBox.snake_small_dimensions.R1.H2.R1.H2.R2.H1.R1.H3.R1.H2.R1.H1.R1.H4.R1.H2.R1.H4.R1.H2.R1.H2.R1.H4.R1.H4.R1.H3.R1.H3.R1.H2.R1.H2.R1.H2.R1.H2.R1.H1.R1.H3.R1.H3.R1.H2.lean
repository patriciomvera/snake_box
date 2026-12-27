import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s23851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067235512366) (lf 155653) (lf 155653)) (node (lf 11068532865974057385996) (lf 1153042460281896972) (lf 11068532865974057385996) (lf 11068532865974057385996)) (lf 14698602707) (lf 14020088513050675347516)) (node (node (lf 11476885643) (lf 981902378725490742) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460757) (lf 1153018271696814102) (lf 134702859460757) (lf 134702859460757)) (lf 1892579) (lf 3522847)) (node (node (lf 10805780631) (lf 9372081021903331885156) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 140750643003460) (lf 68723570860085) (lf 68723570860085)) (lf 1859755) (lf 3391859)) (node (node (lf 1351717) (lf 140752723410980) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 140750240546872) (lf 13758980291) (lf 13758980291)) (lf 9445818463007429755056) (lf 1135007170716205110))) (node (node (node (lf 1335435) (lf 9298194936729743179822) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 6789140487533087719438) (lf 131404458745999) (lf 131404458745999)) (lf 1108007568553853078) (lf 1720444884832141406)) (node (node (lf 1140973581) (lf 1026938375267713082) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 6789140494130157486106) (lf 135802102669463) (lf 135802102669463)) (lf 9003074083391570215076) (lf 3424567)) (node (node (lf 14698111115) (lf 1022408384407977998) (lf 14698111115) (lf 14698111115)) (node (lf 1144019321196298414) (lf 7231952429390097743908) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16175177957) (lf 3473789)) (node (node (lf 127005875314855) (lf 1044959919931719728) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 140751448555600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056439) (lf 1035940073541779532))) (node (node (node (lf 188423) (lf 8043699249423435006004) (lf 188423) (lf 188423)) (node (lf 1080961229026295952) (lf 1153035863346249742) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9224371956933029675210) (lf 17249059068)) (node (node (lf 7674638256168252850316) (lf 16107880560) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 828752502127525924) (lf 3825655849) (lf 3825655849)) (lf 7047274537) (lf 3342661)) (node (node (lf 12684894357) (lf 124805308399638) (lf 12684894357) (lf 12684894357)) (node (lf 14161633475) (lf 855785096081768496) (lf 14161633475) (lf 14161633475)) (lf 16175194287) (lf 11678048302)) (node (node (lf 7046766629) (lf 17181728958) (lf 7046766629) (lf 7046766629)) (lf 8707854109071898083468) (lf 8389566517) (lf 16107233392))) (node (node (node (lf 1253521) (lf 9371972909123995729972) (lf 1253521) (lf 1253521)) (node (lf 1482805) (lf 7674692292762348781588) (lf 1482805) (lf 1482805)) (lf 8523604059) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 139654083887216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 936849888300892216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 892971) (lf 3391845)) (node (node (lf 6375563287) (lf 124807724400708) (lf 6375563287) (lf 6375563287)) (node (lf 15503794375) (lf 1153030368069730352) (lf 15503794375) (lf 15503794375)) (lf 132507191877809) (lf 12080701492)) (node (node (lf 483371) (lf 846764700271607820) (lf 483371) (lf 483371)) (lf 1071971074081079438) (lf 16577781943) (lf 1144034161180262490)))) (node (node (node (node (lf 548871) (lf 112161863598126) (lf 548871) (lf 548871)) (node (lf 11142328842871013457958) (lf 720658413281001486) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 14698569875) (lf 141304224719069)) (node (node (lf 5167489035) (lf 9372026953419035902006) (lf 5167489035) (lf 5167489035)) (node (lf 9002839869819446395028) (lf 855787293360226326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 57731139018789) (lf 3391789)) (node (node (lf 12416458905) (lf 124805308317708) (lf 12416458905) (lf 12416458905)) (node (lf 1024061) (lf 999913477223727184) (lf 1024061) (lf 1024061)) (lf 9224444023323630321834) (lf 3252619)) (node (node (lf 99517145063587) (lf 124807321796646) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794251) (lf 8191345261806441168952) (lf 1794251) (lf 1794251)) (lf 958515) (lf 918836587625283642))) (node (node (node (lf 1597603) (lf 9372080992216517935150) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 6936768483318561112078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 104576584825608357357961290) (lf 141304358953151)) (node (node (lf 5435957261) (lf 9371972912422530613306) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 8191147086930162090010) (lf 135802505322647) (lf 135802505322647)) (lf 108203214782563847118798886) (lf 3473723)) (node (node (lf 981886983751221386) (lf 140752723230734) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094107697) (lf 7674692301558441803812) (lf 4094107697) (lf 4094107697)) (lf 15906676941) (lf 3383707)) (node (node (lf 6715398561535624495238) (lf 1022424879901212728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082829) (lf 1153035866970128452) (lf 114912724082829) (lf 114912724082829)) (lf 2056419) (lf 1753221))) (node (node (node (lf 1237127) (lf 119858847760436) (lf 1237127) (lf 1237127)) (node (lf 3959857203) (lf 720658413683654676) (lf 3959857203) (lf 3959857203)) (lf 9224371956382669815962) (lf 3162371)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (node (lf 101717107974297) (lf 828753601639153702) (lf 101717107974297) (lf 101717107974297)) (lf 132506789404873) (lf 3457357)) (node (node (lf 14832607393) (lf 140752723296278) (lf 14832607393) (lf 14832607393)) (node (lf 1459208065340948484) (lf 8560118009296671146032) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 2089199) (lf 1035923580733145134)) (node (node (lf 11342766245) (lf 1022438074846249028) (lf 11342766245) (lf 11342766245)) (lf 14966988999) (lf 16443547829) (lf 16912539772))) (node (node (node (lf 1646745) (lf 9372080995515052818484) (lf 1646745) (lf 1646745)) (node (lf 33538661720085) (lf 747685509140365334) (lf 33538661720085) (lf 33538661720085)) (lf 14967070935) (lf 3211535)) (node (node (lf 151736094466052) (lf 1144034166481862746) (lf 151736094466052) (lf 151736094466052)) (node (lf 105015911211163) (lf 104466222415932) (lf 105015911211163) (lf 105015911211163)) (lf 811051) (lf 3359079)) (node (node (lf 157236471218190) (lf 124809469231198) (lf 157236471218190) (lf 157236471218190)) (node (lf 15503909063) (lf 8191345257408394657840) (lf 15503909063) (lf 15503909063)) (lf 141303419347153) (lf 1080962875541815348)) (node (node (lf 11745452171) (lf 999887087602483212) (lf 11745452171) (lf 11745452171)) (lf 1712209) (lf 1693418338862825528) (lf 1144039658738401380)))) (node (node (node (node (lf 1138821) (lf 131953073193006) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 828750301896310798) (lf 97318524510351) (lf 97318524510351)) (lf 118211661586583) (lf 9445872513900345131228)) (node (node (lf 918813498284261508) (lf 14362820666) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772698647) (lf 1153042460952985622) (lf 31339772698647) (lf 31339772698647)) (lf 134705812644005) (lf 3359023)) (node (node (lf 6107127827) (lf 124807321583628) (lf 6107127827) (lf 6107127827)) (node (lf 16980091067) (lf 1044957170078908510) (lf 16980091067) (lf 16980091067)) (lf 7584194637) (lf 3449251)) (node (node (lf 1026913085091496068) (lf 1044959919260631078) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 999903583498125372) (lf 1679437) (lf 1679437)) (lf 811091) (lf 1080966174076698682))) (node (node (node (lf 303109) (lf 9297978767246163886132) (lf 303109) (lf 303109)) (node (lf 7583703087) (lf 6936804512115580141582) (lf 7583703087) (lf 7583703087)) (lf 104576584825607806998102042) (lf 140204310257855)) (node (node (lf 11879456911) (lf 119860458373196) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925142) (lf 1153022670011826202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135805189808295) (lf 3375425)) (node (node (lf 14832378011) (lf 1022408384810631188) (lf 14832378011) (lf 14832378011)) (node (lf 21475295280) (lf 6789194543922755797030) (lf 21475295280) (lf 21475295280)) (lf 8523751535) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 124807321976892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 1153043564356943952) (lf 121510062301325) (lf 121510062301325)) (lf 1859763) (lf 14630469639))) (node (node (node (lf 1187975) (lf 138550545711156) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 104464343269396) (lf 12550840499) (lf 12550840499)) (lf 68725718605901) (lf 3547567)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (node (lf 833265998702641304) (lf 846773497706807344) (lf 833265998702641304) (lf 833265998702641304)) (lf 1080992019110461640) (lf 3473755)) (node (node (lf 14832607373) (lf 1022424877887946778) (lf 14832607373) (lf 14832607373)) (node (lf 8412634141899923931268) (lf 8191201142220318539824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454063665) (lf 1144009971790233646)) (node (node (lf 11879653541) (lf 140752723689542) (lf 11879653541) (lf 11879653541)) (lf 14966988943) (lf 974903) (lf 17046757502))) (node (node (node (lf 1812045835) (lf 112162400469046) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 104464343285782) (lf 101716973740181) (lf 101716973740181)) (lf 139652943790294) (lf 3227925)) (node (node (lf 1237015) (lf 1144040763551629414) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 999902482107449404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1941731) (lf 3391851)) (node (node (lf 3422855203) (lf 17181925536) (lf 3422855203) (lf 3422855203)) (node (lf 15638012103) (lf 1153049059767681072) (lf 15638012103) (lf 15638012103)) (lf 141303419314353) (lf 1144013270325116980)) (node (node (lf 3288686629) (lf 8560081960708442816524) (lf 3288686629) (lf 3288686629)) (lf 16174948557) (lf 1007675) (lf 1144040758250029158)))) (node (node (node (node (lf 1204359) (lf 1080981569990950958) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 990879888481943566) (lf 131404458762415) (lf 131404458762415)) (lf 1108007568553951430) (lf 9335178535360133824700)) (node (node (lf 11745239183) (lf 131953878499386) (lf 11745239183) (lf 11745239183)) (node (lf 105015777091751) (lf 104464343318554) (lf 105015777091751) (lf 105015777091751)) (lf 9003074085041039229124) (lf 3375413)) (node (node (lf 10404369013426299748362) (lf 1044959917515800588) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200551866551) (lf 855780697229885476) (lf 140200551866551) (lf 140200551866551)) (lf 893029) (lf 3375485)) (node (node (lf 1368103) (lf 124807321878576) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 1153035866433257532) (lf 51132727140421) (lf 51132727140421)) (lf 2023669) (lf 13691314252))) (node (node (node (lf 1351813) (lf 8412553066105004310580) (lf 1351813) (lf 1351813)) (node (lf 97318457376912) (lf 1153024868229808142) (lf 97318457376912) (lf 97318457376912)) (lf 121510733373595) (lf 9445881521099197104318)) (node (node (lf 14026940557) (lf 138552156323916) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 1153035864151556122) (lf 1515577) (lf 1515577)) (lf 9076870067985174806694) (lf 3522881)) (node (node (lf 12684845197) (lf 1022431474555158548) (lf 12684845197) (lf 12684845197)) (node (lf 13356277955) (lf 8560118003799113007142) (lf 13356277955) (lf 13356277955)) (lf 8523735087) (lf 819750798618968110)) (node (node (lf 3825541159) (lf 140752723607612) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1153049062854688862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024117) (lf 15301927012))) (node (node (node (lf 1187973) (lf 1144031965176905780) (lf 1187973) (lf 1187973)) (node (lf 12282388643) (lf 7674584206371291693076) (lf 12282388643) (lf 12282388643)) (lf 16980353243) (lf 3227913)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487963) (lf 999895885037682736) (lf 33539064487963) (lf 33539064487963)) (lf 1080992019110232232) (lf 3408225)) (node (node (lf 990895282853200012) (lf 124806382223408) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1630279) (lf 990896383438061616) (lf 1630279) (lf 1630279)) (lf 13577312605488242360368) (lf 837768495663366196)) (node (node (lf 15637815465) (lf 1044959922884509788) (lf 15637815465) (lf 15637815465)) (lf 14966907023) (lf 17114783975) (lf 139652339056647))) (node (node (node (lf 13624254603) (lf 125356540198966) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 140748227002390) (lf 101716973625493) (lf 101716973625493)) (lf 193520355475536) (lf 3211543)) (node (node (lf 963853893275631750) (lf 9372081016405773746266) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124085) (lf 122058542678110) (lf 4094124085) (lf 4094124085)) (lf 1958115) (lf 3408241)) (node (node (lf 11476983971) (lf 1022420480512458788) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8191201146618365050936) (lf 1663051) (lf 1663051)) (lf 9445818464107210014896) (lf 12214902838)) (node (node (lf 4094042125) (lf 1153024868095590412) (lf 4094042125) (lf 4094042125)) (lf 132505178579089) (lf 2056379) (lf 98967723868206))))) (node (node (node (node (node (lf 548869) (lf 102266258800686) (lf 548869) (lf 548869)) (node (lf 11068532865973654683660) (lf 1153043559793541132) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 14430134467) (lf 14020088513050675216444)) (node (node (lf 13624369291) (lf 1135024766056366134) (lf 13624369291) (lf 13624369291)) (node (lf 6936804533563976614036) (lf 6936804516513626652694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1859779) (lf 3178789)) (node (node (lf 12416393367) (lf 9298240003512342544486) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 999907979665588294) (lf 8389107771) (lf 8389107771)) (lf 2056395) (lf 3424627)) (node (node (lf 6778298403) (lf 1022418281623388198) (lf 6778298403) (lf 6778298403)) (node (lf 14698520779) (lf 8117504242315940200504) (lf 14698520779) (lf 14698520779)) (lf 974965) (lf 1144014369836744758))) (node (node (node (lf 1597579) (lf 9371981913024715604014) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 1153011674090078222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798001593970114710) (lf 1720444884832075870)) (node (node (lf 3288473615) (lf 1135024766324801594) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841239) (lf 6789194537325686030362) (lf 105015642841239) (lf 105015642841239)) (lf 1892455) (lf 3473719)) (node (node (lf 14698373275) (lf 124807321600014) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044470) (lf 7674674287159932289060) (lf 139650796044470) (lf 139650796044470)) (lf 16980517101) (lf 3506557)) (node (node (lf 100617059360931) (lf 140754334122032) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939109294114947084) (lf 140752253861980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023651) (lf 1135019265344110668))) (node (node (node (lf 319495) (lf 8855355988668131672116) (lf 319495) (lf 319495)) (node (lf 131953274978448) (lf 1153042460416114702) (lf 131953274978448) (lf 131953274978448)) (lf 9224371956933029675162) (lf 141304291885296)) (node (node (lf 1204243) (lf 16913186940) (lf 1204243) (lf 1204243)) (node (lf 466997) (lf 846766900637040676) (lf 466997) (lf 466997)) (lf 7584161893) (lf 3211591)) (node (node (lf 14832378005) (lf 1022420479572934678) (lf 14832378005) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 7674674293757002055728) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114718439) (lf 117659422203950)) (node (node (lf 3825606697) (lf 17181925566) (lf 3825606697) (lf 3825606697)) (lf 14027415751) (lf 7852564533) (lf 16912449541))) (node (node (node (lf 1384593) (lf 8855473082258443518004) (lf 1384593) (lf 1384593)) (node (lf 33538930286629) (lf 8191201126827155750932) (lf 33538930286629) (lf 33538930286629)) (lf 778331) (lf 3260685)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 990893083829436472) (lf 105016045559979) (lf 105016045559979)) (lf 909411) (lf 3424613)) (node (node (lf 6375563279) (lf 124807858618438) (lf 6375563279) (lf 6375563279)) (node (lf 14430036163) (lf 8117504237917893689392) (lf 14430036163) (lf 14430036163)) (lf 141303419347177) (lf 981883683739484212)) (node (node (lf 3959808043) (lf 104464343203852) (lf 3959808043) (lf 3959808043)) (lf 1071978771065159822) (lf 16577650871) (lf 1035953267681312868)))) (node (node (node (node (lf 548875) (lf 14362722350) (lf 548875) (lf 548875)) (node (lf 11142328842871013457934) (lf 1153003977508569102) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 981902380672499858) (lf 141304224719037)) (node (node (lf 9887797105876965343236) (lf 9372080996614564446262) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9002857884217955877012) (lf 1153024868766679062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 107598678076773038304280644) (lf 3440941)) (node (node (lf 828750302635278484) (lf 1022407284762116108) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8389107765) (lf 140751448309840) (lf 8389107765) (lf 8389107765)) (lf 1941613) (lf 3375481)) (node (node (lf 125906229436579) (lf 1022424878693253158) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 1153042463234687032) (lf 1663115) (lf 1663115)) (lf 974947) (lf 12483338298))) (node (node (node (lf 7158066364012550996100) (lf 6863008549512073887796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 855780695753490446) (lf 1450033) (lf 1450033)) (lf 104576584825608357357961242) (lf 141304358887647)) (node (node (lf 5436219409) (lf 9372026955618059157562) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 1153018271965249562) (lf 135801968320663) (lf 135801968320663)) (lf 135805324288199) (lf 3506491)) (node (node (lf 10805797013) (lf 140754333843470) (lf 10805797013) (lf 10805797013)) (node (lf 175925887434800) (lf 8191201135623248773156) (lf 175925887434800) (lf 175925887434800)) (lf 16980484301) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 1022438074040942648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 1153042464039993412) (lf 121510062301381) (lf 121510062301381)) (lf 2056403) (lf 1753223))) (node (node (node (lf 1368199) (lf 125356405981236) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 738678309751390228) (lf 3959873587) (lf 3959873587)) (lf 1810525) (lf 3195139)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (node (lf 833265998702641304) (lf 846768000148668454) (lf 833265998702641304) (lf 833265998702641304)) (lf 132506789404841) (lf 3244369)) (node (node (lf 12684796045) (lf 124805308432410) (lf 12684796045) (lf 12684796045)) (node (lf 1459221259480481796) (lf 1153022671488221232) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 17114718383) (lf 1080959577006932014)) (node (node (lf 11879653543) (lf 1022439174357893188) (lf 11879653543) (lf 11879653543)) (lf 16040730823) (lf 138554908639412) (lf 17046683653))) (node (node (node (lf 1646761) (lf 102266795671606) (lf 1646761) (lf 1646761)) (node (lf 93091568025198314593337380) (lf 792721505414152214) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699612375) (lf 3244303)) (node (node (lf 12147925139) (lf 1135032464785244260) (lf 12147925139) (lf 12147925139)) (node (lf 102816351084699) (lf 882808891795603516) (lf 102816351084699) (lf 102816351084699)) (lf 614443) (lf 3424615)) (node (node (lf 10805772432) (lf 138003608764510) (lf 10805772432) (lf 10805772432)) (node (lf 8486466154191170060422) (lf 8560280138883256778800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141303419347121) (lf 1080962875676033076)) (node (node (lf 12550758563) (lf 140748226920460) (lf 12550758563) (lf 12550758563)) (lf 7583965261) (lf 1024123) (lf 1135033558995271782)))) (node (node (node (node (lf 1204357) (lf 138550143057966) (lf 1204357) (lf 1204357)) (node (lf 105015240155303) (lf 846764700405825550) (lf 105015240155303) (lf 105015240155303)) (lf 135804653068487) (lf 9445872513900345131196)) (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695334) (lf 1153043560464629782) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 128108474179749) (lf 3408175)) (node (node (lf 3959644171) (lf 1022424876948422668) (lf 3959644171) (lf 3959644171)) (node (lf 16980091061) (lf 140752387833950) (lf 16980091061) (lf 16980091061)) (lf 925805) (lf 3473785)) (node (node (lf 8412526037914533249156) (lf 140752723427366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 140750240579644) (lf 44535388921925) (lf 44535388921925)) (lf 811059) (lf 1080966174210916410))) (node (node (node (lf 565253) (lf 9371765743541136310324) (lf 565253) (lf 565253)) (node (lf 925745) (lf 855785093800067086) (lf 925745) (lf 925745)) (lf 122610379350227) (lf 9445881521099734106334)) (node (node (lf 14026940559) (lf 125358016593996) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 855787293628661786) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076870068535266394310) (lf 3408193)) (node (node (lf 10403094669) (lf 1022418280415428628) (lf 10403094669) (lf 10403094669)) (node (lf 175925887434800) (lf 8560081975002093977638) (lf 175925887434800) (lf 175925887434800)) (lf 7584210991) (lf 3539327)) (node (node (lf 1384489) (lf 1022424880169648188) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1153049061915164752) (lf 130306155323533) (lf 130306155323533)) (lf 1728691) (lf 14630838362))) (node (node (node (lf 1253511) (lf 139650057355316) (lf 1253511) (lf 1253511)) (node (lf 12148170915) (lf 936836693356052500) (lf 12148170915) (lf 12148170915)) (lf 8389369933) (lf 3383707)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (node (lf 101717040758936) (lf 104465417109552) (lf 101717040758936) (lf 101717040758936)) (lf 1080992019110461608) (lf 3490139)) (node (node (lf 846764701211852940) (lf 1022438072027676698) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026930679425286276) (lf 8560136023695180660784) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13577312605488510992464) (lf 1144009971319816199)) (node (node (lf 12416524453) (lf 1022438075651555408) (lf 12416524453) (lf 12416524453)) (lf 16040730767) (lf 8523800679) (lf 119861129830490))) (node (node (node (lf 9597722763) (lf 9371864823832450269238) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 990879889018814486) (lf 99517816152213) (lf 99517816152213)) (lf 778333) (lf 3277077)) (node (node (lf 1252030384766599174) (lf 1135039061855010928) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9224218816401005428890) (lf 140750106132540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056429) (lf 3457387)) (node (node (lf 11208532131) (lf 1022408385884373028) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 855787295641927736) (lf 14027399365) (lf 14027399365)) (lf 132506789224625) (lf 1144013270459334708)) (node (node (lf 4094042155) (lf 1153018271025725452) (lf 4094042155) (lf 4094042155)) (lf 16174948553) (lf 2072827) (lf 1135039056553410672)))) (node (node (node (node (lf 1335431) (lf 1144031964774252590) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 999887087736700942) (lf 131403519221903) (lf 131403519221903)) (lf 999917328870719638) (lf 2089087)) (node (node (lf 11745222795) (lf 138550948364346) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091735) (lf 990879889287249946) (lf 105015777091735) (lf 105015777091735)) (lf 9003074085041039229092) (lf 3424565)) (node (node (lf 12550627475) (lf 140752723214348) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866543) (lf 8560081973902582349860) (lf 140200551866543) (lf 140200551866543)) (lf 8389501005) (lf 3391869)) (node (node (lf 56628003282983) (lf 1022424879364341808) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388872717) (lf 1153042463503122492) (lf 44535388872717) (lf 44535388872717)) (lf 2007267) (lf 117661435469900))) (node (node (node (lf 1613957) (lf 9297996781644673400884) (lf 1613957) (lf 1613957)) (node (lf 131953275027624) (lf 140750240202766) (lf 131953275027624) (lf 131953275027624)) (lf 122610245066907) (lf 9408965512754617893054)) (node (node (lf 11879587985) (lf 139651667968076) (lf 11879587985) (lf 11879587985)) (node (lf 3825655861) (lf 8191345245313766752282) (lf 3825655861) (lf 3825655861)) (lf 1908841) (lf 3547567)) (node (node (lf 14832328845) (lf 1022438071625023508) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 1153022670817132582) (lf 13624713411) (lf 13624713411)) (lf 16175194343) (lf 819750798753185838)) (node (node (lf 7046766631) (lf 140754334220348) (lf 7046766631) (lf 7046766631)) (lf 8707800064226900869260) (lf 958565) (lf 15436128358))) (node (node (node (lf 1253509) (lf 9298140896832749518900) (lf 1253509) (lf 1253509)) (node (lf 12282388627) (lf 855780696156143636) (lf 12282388627) (lf 12282388627)) (lf 16980353229) (lf 3260681)) (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281258) (lf 140749300826160) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1080992018976014504) (lf 3473761)) (node (node (lf 990895282450497676) (lf 124806919094328) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 179225160597510) (lf 140750240481328) (lf 179225160597510) (lf 179225160597510)) (lf 13577312604388730732592) (lf 918833288956182580)) (node (node (lf 15637881001) (lf 140752723869788) (lf 15637881001) (lf 15637881001)) (lf 16040845455) (lf 17114783959) (lf 1035947770123173978))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025317) (lf 6789140491931134230550) (lf 134702591025317) (lf 134702591025317)) (lf 827491) (lf 3277079)) (node (node (lf 963870386017198214) (lf 9298194966416557129828) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499771) (lf 127556100817000) (lf 499771) (lf 499771)) (lf 1958091) (lf 3441009)) (node (node (lf 12013854883) (lf 1022424878559035428) (lf 12013854883) (lf 12013854883)) (node (lf 5167996995) (lf 1153024871048380472) (lf 5167996995) (lf 5167996995)) (lf 8892402629997261095088) (lf 12214919222)) (node (node (lf 4093943821) (lf 140750240186380) (lf 4093943821) (lf 4093943821)) (lf 1080978823225868432) (lf 2072701) (lf 8855247898978539700270))))) (node (node (node (node (node (lf 90119) (lf 8486340039101441851438) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 720657313769357326) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 14020088513050138345532)) (node (node (lf 7453250302387237781643) (lf 9371972910223507357750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 8117396137233185439766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1859747) (lf 3162407)) (node (node (lf 10805780629) (lf 9372026979807314968678) (lf 10805780629) (lf 10805780629)) (node (lf 499765) (lf 140750777221190) (lf 499765) (lf 499765)) (lf 2056363) (lf 3506547)) (node (node (lf 6778429477) (lf 828753599156125734) (lf 6778429477) (lf 6778429477)) (node (lf 13758980235) (lf 8191291218610912624696) (lf 13758980235) (lf 13758980235)) (lf 958563) (lf 1144014369970962486))) (node (node (node (lf 1335443) (lf 9298239972726016966702) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 1153012773601722382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1794139) (lf 14093884496544902529118)) (node (node (lf 5435957263) (lf 1144031965579558970) (lf 5435957263) (lf 5435957263)) (node (lf 100617327796375) (lf 6936768489915630878746) (lf 100617327796375) (lf 100617327796375)) (lf 57731273252903) (lf 3359035)) (node (node (lf 120409073868947) (lf 1022424877082640398) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796044462) (lf 8117396144929766834212) (lf 139650796044462) (lf 139650796044462)) (lf 16175177933) (lf 3539325)) (node (node (lf 127005875298467) (lf 1022420481854636088) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 140752388079710) (lf 114912724082885) (lf 114912724082885)) (lf 2023635) (lf 1144026464464650316))) (node (node (node (lf 581639) (lf 9298077846437966217268) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1153043559927758862) (lf 1466419) (lf 1466419)) (lf 9224371956933029609626) (lf 17249059056)) (node (node (lf 1543675923) (lf 17047404670) (lf 1543675923) (lf 1543675923)) (node (lf 466985) (lf 990882088713158692) (lf 466985) (lf 466985)) (lf 7047258153) (lf 3260743)) (node (node (lf 12684894349) (lf 1022424877619511318) (lf 12684894349) (lf 12684894349)) (node (lf 1613893) (lf 8117396151526836600880) (lf 1613893) (lf 1613893)) (lf 1958119) (lf 117659422220334)) (node (node (lf 7046832169) (lf 1022425980218163268) (lf 7046832169) (lf 7046832169)) (lf 14966989003) (lf 16980549861) (lf 16912523388))) (node (node (node (lf 1646737) (lf 9371981916323250487348) (lf 1646737) (lf 1646737)) (node (lf 33538930286613) (lf 1153024868632461332) (lf 33538930286613) (lf 33538930286613)) (lf 1040479) (lf 3326221)) (node (node (lf 151734014066692) (lf 1080983771698561114) (lf 151734014066692) (lf 151734014066692)) (node (lf 105016045559963) (lf 999900283084193848) (lf 105016045559963) (lf 105016045559963)) (lf 909387) (lf 3457381)) (node (node (lf 6375530511) (lf 124808529707088) (lf 6375530511) (lf 6375530511)) (node (lf 15503777987) (lf 8191291214212866113584) (lf 15503777987) (lf 15503777987)) (lf 132507057856721) (lf 1026919680013271092)) (node (node (lf 11745452195) (lf 936836692819181580) (lf 11745452195) (lf 11745452195)) (lf 1071978771065127054) (lf 1144050110474928310) (lf 1144039658604183652)))) (node (node (node (node (lf 548883) (lf 119858445107246) (lf 548883) (lf 548883)) (node (lf 97318524510375) (lf 720660612304289806) (lf 97318524510375) (lf 97318524510375)) (lf 122609976631495) (lf 141304224653533)) (node (node (lf 13758472331) (lf 112162668904506) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 140750240268310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 107598678076773038304280612) (lf 3457325)) (node (node (lf 1269787) (lf 1022413881831981068) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 999920074293493852) (lf 12685107381) (lf 12685107381)) (lf 7584194661) (lf 3408249)) (node (node (lf 125906229469349) (lf 1022425978204897318) (lf 125906229469349) (lf 125906229469349)) (node (lf 14698504387) (lf 1153043562746331192) (lf 14698504387) (lf 14698504387)) (lf 974931) (lf 12483354682))) (node (node (node (lf 106501) (lf 100067638165556) (lf 106501) (lf 106501)) (node (lf 401455) (lf 8191147080333092323342) (lf 401455) (lf 401455)) (lf 104576584825608357357895706) (lf 141304358887615)) (node (node (lf 9731956877) (lf 9372080998813587701818) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 6936804518712649908250) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805324288167) (lf 3522875)) (node (node (lf 10805797005) (lf 124805308383252) (lf 10805797005) (lf 10805797005)) (node (lf 21475328056) (lf 1153024869706203172) (lf 21475328056) (lf 21475328056)) (lf 1957999) (lf 3441023)) (node (node (lf 8486322021408760414342) (lf 1044959920468590648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 8560280156475442823248) (lf 130306155323589) (lf 130306155323589)) (lf 2056371) (lf 14630469637))) (node (node (node (lf 1630343) (lf 126455917625396) (lf 1630343) (lf 1630343)) (node (lf 3959840803) (lf 828750302298963988) (lf 3959840803) (lf 3959840803)) (lf 6241869901) (lf 3416479)) (node (node (lf 5570256915) (lf 138553095848026) (lf 5570256915) (lf 5570256915)) (node (lf 101717040857256) (lf 104464746020902) (lf 101717040857256) (lf 101717040857256)) (lf 132506789388489) (lf 3359067)) (node (node (lf 14832279693) (lf 1022407285701640218) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311491) (lf 855787295105056816) (lf 125907840311491) (lf 125907840311491)) (lf 1958063) (lf 1080959577141149742)) (node (node (lf 12416524455) (lf 1044959921273897028) (lf 12416524455) (lf 12416524455)) (lf 14027382927) (lf 1040503) (lf 17046741118))) (node (node (node (lf 7379454317793767374980) (lf 963872587052957750) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93091568025198314593337364) (lf 828750302433181718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 17114587355) (lf 3178773)) (node (node (lf 12147957909) (lf 1144039664040001636) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 936852087324147772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 109412288176133264657432618) (lf 3457383)) (node (node (lf 2617548835) (lf 127558583844968) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1153042462697816112) (lf 13490512069) (lf 13490512069)) (lf 132507057660081) (lf 1135006071070359604)) (node (node (lf 12550758539) (lf 6789140486433576091660) (lf 12550758539) (lf 12550758539)) (lf 5436448785) (lf 1040507) (lf 1144040758115811430)))) (node (node (node (node (lf 1335429) (lf 139649654702126) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 104464343220238) (lf 97318524477583) (lf 97318524477583)) (lf 122609976533143) (lf 9445872513900345000124)) (node (node (lf 3154255887) (lf 125356808634426) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968695318) (lf 738678310154043418) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 130307497435301) (lf 3440943)) (node (node (lf 6107127819) (lf 1022431474018287628) (lf 6107127819) (lf 6107127819)) (node (lf 138551150198964) (lf 140753058922600) (lf 138551150198964) (lf 138551150198964)) (lf 8389501029) (lf 3187075)) (node (node (lf 1026919682161262724) (lf 1022418282294476848) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 1153029269363392572) (lf 44535388921869) (lf 44535388921869)) (lf 679987) (lf 1135009369605242938))) (node (node (node (lf 1155205) (lf 102266661453876) (lf 1155205) (lf 1155205)) (node (lf 132503030849705) (lf 1153022669206519822) (lf 132503030849705) (lf 132503030849705)) (lf 122610379350171) (lf 9445881521099734106302)) (node (node (lf 10805715085) (lf 126457528238156) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1153024869035114522) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076870068535266394278) (lf 3440961)) (node (node (lf 12684845205) (lf 1022420479438716948) (lf 12684845205) (lf 12684845205)) (node (lf 1597507) (lf 1153018272770555942) (lf 1597507) (lf 1597507)) (lf 8523735143) (lf 1089543)) (node (node (lf 2751782949) (lf 1022438074309378108) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1153043565162250332) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056518695862450) (lf 15301910628))) (node (node (node (lf 1384583) (lf 1080981570393604148) (lf 1384583) (lf 1384583)) (node (lf 12148170899) (lf 999887088139354132) (lf 12148170899) (lf 12148170899)) (lf 139103053766861) (lf 3178761)) (node (node (lf 14161191059) (lf 138553766936676) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 936845490254381104) (lf 101716906541208) (lf 101716906541208)) (lf 8855486620552901755048) (lf 3539291)) (node (node (lf 990879889287708812) (lf 124805576917028) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026932878448541828) (lf 1153024870511509552) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13577312605488510992432) (lf 1144009971924451374)) (node (node (lf 15637749925) (lf 1044959922079203408) (lf 15637749925) (lf 15637749925)) (lf 14966939847) (lf 8523800631) (lf 126458199597158))) (node (node (node (lf 10403029131) (lf 14362787894) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 999887088273571862) (lf 103916265447589) (lf 103916265447589)) (lf 778321) (lf 3326229)) (node (node (lf 118209782161559) (lf 1144052858179534972) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227823600260169882) (lf 114361961283664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1941707) (lf 3285391)) (node (node (lf 11476967587) (lf 1022413883442593828) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 7674692312553558081592) (lf 15638012101) (lf 15638012101)) (lf 141303419117745) (lf 837769595174993974)) (node (node (lf 4094042149) (lf 7674692288364302270476) (lf 4094042149) (lf 4094042149)) (lf 16174948497) (lf 2089211) (lf 1144052852743716988)))) (node (node (node (node (lf 1597575) (lf 8855419035764380090414) (lf 1597575) (lf 1597575)) (node (lf 105015105904783) (lf 1044923084010487822) (lf 105015105904783) (lf 105015105904783)) (lf 1108007568553951382) (lf 14093884496544902529118)) (node (node (lf 783705509597364358) (lf 139650460008506) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505339063) (lf 999887088542007322) (lf 135802505339063) (lf 135802505339063)) (lf 8707908163813707907236) (lf 3473717)) (node (node (lf 14698111123) (lf 1022398488803180558) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833775) (lf 1153018272636338212) (lf 140200551833775) (lf 140200551833775)) (lf 1024109) (lf 3416479)) (node (node (lf 56628540203047) (lf 1022431476434206768) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140365) (lf 1153043563014766652) (lf 51132727140365) (lf 51132727140365)) (lf 2007251) (lf 981896878013235276))) (node (node (node (lf 1105927) (lf 9371783757939645825076) (lf 1105927) (lf 1105927)) (node (lf 1080961229026295952) (lf 1153029266276384782) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122610245001371) (lf 141304359002353)) (node (node (lf 14027071633) (lf 14631485530) (lf 14027071633) (lf 14027071633)) (node (lf 3825655861) (lf 1153042461221421082) (lf 3825655861) (lf 3825655861)) (lf 7047274597) (lf 3227973)) (node (node (lf 14832607387) (lf 1044959918052671508) (lf 14832607387) (lf 14832607387)) (node (lf 14161584323) (lf 1153024869840420902) (lf 14161584323) (lf 14161584323)) (lf 17114734831) (lf 837765197128482862)) (node (node (lf 3288670245) (lf 124807724646468) (lf 3288670245) (lf 3288670245)) (lf 8707854109071898132620) (lf 958517) (lf 15436144742))) (node (node (node (lf 1384581) (lf 8486529193584326639668) (lf 1384581) (lf 1384581)) (node (lf 12550824099) (lf 1153018271562596372) (lf 12550824099) (lf 12550824099)) (lf 138553297944780) (lf 3326217)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281242) (lf 846777895753318456) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 909421) (lf 3490145)) (node (node (lf 990895282853150860) (lf 124807187529788) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 179227241013254) (lf 1153029268558086192) (lf 179227241013254) (lf 179227241013254)) (lf 132507192074449) (lf 12080685108)) (node (node (lf 1400875) (lf 140753059471464) (lf 1400875) (lf 1400875)) (lf 1071978771065159878) (lf 17114783927) (lf 1135026961925505114))) (node (node (node (lf 11476787339) (lf 138550679928886) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 6789194535126662774806) (lf 134702591025301) (lf 134702591025301)) (lf 843875) (lf 3162395)) (node (node (lf 963870385950048390) (lf 9371981942711529554020) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107771) (lf 17181425824) (lf 8389107771) (lf 8389107771)) (lf 1958059) (lf 3457393)) (node (node (lf 12013887651) (lf 1022438072698765348) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 990896383974932536) (lf 6107537483) (lf 6107537483)) (lf 9445818464107209818288) (lf 1026920779524898870)) (node (node (lf 11068532865974057386020) (lf 1153029266142167052) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 1728595) (lf 68727329366109) (lf 9297969756748374245422))))) (node (node (node (node (node (lf 155655) (lf 9371783754641110941742) (lf 155655) (lf 155655)) (node (lf 26941189316623) (lf 1153002877996924942) (lf 26941189316623) (lf 26941189316623)) (lf 14698569923) (lf 114852565098911132447113276)) (node (node (lf 1155085) (lf 9371981917422762115126) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1153022669743390742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876069) (lf 3375405)) (node (node (lf 12416393365) (lf 9372081023002843512934) (lf 12416393365) (lf 12416393365)) (node (lf 8389107765) (lf 990906277968969808) (lf 8389107765) (lf 8389107765)) (lf 1663147) (lf 3539315)) (node (node (lf 88255274414891845003001860) (lf 1022420480646676518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1153035866164822072) (lf 1663171) (lf 1663171)) (lf 958547) (lf 918836587491065914))) (node (node (node (lf 1597587) (lf 9372026949020989390894) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 6789194530728616263694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 52233044189211) (lf 141304358953183)) (node (node (lf 3288473613) (lf 9298140900131284402234) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 855780696558796826) (lf 105015642742935) (lf 105015642742935)) (lf 108203214782563847118798918) (lf 3391803)) (node (node (lf 120409073868939) (lf 1044959917650018318) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650796011694) (lf 1153022670682914852) (lf 139650796011694) (lf 139650796011694)) (lf 16980484325) (lf 3359103)) (node (node (lf 127005875364007) (lf 124807321944120) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301387) (lf 140753059168360) (lf 121510062301387) (lf 121510062301387)) (lf 2023603) (lf 1144026464598868044))) (node (node (node (lf 1171591) (lf 14362771508) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 1153049057485979662) (lf 3691421747) (lf 3691421747)) (lf 9224362949183415074970) (lf 17249042672)) (node (node (lf 1812111379) (lf 125358956118106) (lf 1812111379) (lf 1812111379)) (node (lf 101717107974313) (lf 999889287967916068) (lf 101717107974313) (lf 101717107974313)) (lf 132506789404901) (lf 3342663)) (node (node (lf 14832377997) (lf 1022438071759241238) (lf 14832377997) (lf 14832377997)) (node (lf 55530505150531) (lf 8191183127821809025072) (lf 55530505150531) (lf 55530505150531)) (lf 16040911023) (lf 1026916381478387758)) (node (node (lf 7046897705) (lf 1022431477776384068) (lf 7046897705) (lf 7046897705)) (lf 14027415695) (lf 16980549813) (lf 16912449543))) (node (node (node (lf 1384601) (lf 9372026952319524274228) (lf 1384601) (lf 1384601)) (node (lf 31339638464533) (lf 720660612841160726) (lf 31339638464533) (lf 31339638464533)) (lf 8523604059) (lf 3162383)) (node (node (lf 1243022085866012676) (lf 1135026967227105370) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015911276715) (lf 140749837697080) (lf 105015911276715) (lf 105015911276715)) (lf 909355) (lf 3539301)) (node (node (lf 157236471218198) (lf 124809335013468) (lf 157236471218198) (lf 157236471218198)) (node (lf 127008023044291) (lf 1153035865627951152) (lf 127008023044291) (lf 127008023044291)) (lf 132507057856689) (lf 1035926879402246196)) (node (node (lf 12550791339) (lf 990879888347725836) (lf 12550791339) (lf 12550791339)) (lf 1071978770662473870) (lf 860217) (lf 1144039658134208519)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125356003328046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155307) (lf 792721504877281294) (lf 105015240155307) (lf 105015240155307)) (lf 122609976631447) (lf 141304224522429)) (node (node (lf 13758505101) (lf 963882482926190650) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 1153035863883120662) (lf 1499191) (lf 1499191)) (lf 134705812644037) (lf 3522861)) (node (node (lf 3959644179) (lf 1022420478901846028) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021045) (lf 140752253616220) (lf 139100906021045) (lf 139100906021045)) (lf 8389533805) (lf 3424633)) (node (node (lf 810740302977712260) (lf 1022431475763118118) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504331) (lf 1153049060304551992) (lf 14698504331) (lf 14698504331)) (lf 974899) (lf 1026922978548154426))) (node (node (node (lf 172037) (lf 963870387895451700) (lf 172037) (lf 172037)) (node (lf 7583703087) (lf 1153018271159943182) (lf 7583703087) (lf 7583703087)) (lf 104576584816600607743361050) (lf 141304358756543)) (node (node (lf 10805715087) (lf 14362968140) (lf 10805715087) (lf 10805715087)) (node (lf 9076653869361651925158) (lf 8117396139432208695322) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 128108608413863) (lf 3350935)) (node (node (lf 12684894363) (lf 1022407285298987028) (lf 12684894363) (lf 12684894363)) (node (lf 21475328048) (lf 140750240383012) (lf 21475328048) (lf 21475328048)) (lf 7584211047) (lf 3473791)) (node (node (lf 8486322024707362447494) (lf 140752723574840) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724033677) (lf 1153042464845299792) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 14630821978))) (node (node (node (lf 1188972292932157444) (lf 131953475846196) (lf 1188972292932157444) (lf 1188972292932157444)) (node (lf 12282405043) (lf 846764700808478740) (lf 12282405043) (lf 12282405043)) (lf 8389369947) (lf 3514795)) (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (node (lf 101717040857240) (lf 999890387479543846) (lf 101717040857240) (lf 101717040857240)) (lf 132506789388457) (lf 3391835)) (node (node (lf 14832607381) (lf 124807321698330) (lf 14832607381) (lf 14832607381)) (node (lf 918844288368394372) (lf 7674692308155511570480) (lf 918844288368394372) (lf 918844288368394372)) (lf 1974385) (lf 1135002772669693998)) (node (node (lf 15637749927) (lf 140752723673156) (lf 15637749927) (lf 15637749927)) (lf 16040845521) (lf 974951) (lf 17046683655))) (node (node (node (lf 1006739467) (lf 9371783759039157452854) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 846764700942696470) (lf 101716973740197) (lf 101716973740197)) (lf 17114587351) (lf 3195157)) (node (node (lf 810731505810817156) (lf 1135033564296872038) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 990895282852692028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1958125) (lf 3359083)) (node (node (lf 2885984291) (lf 17181728928) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 1153043562209460272) (lf 14027399367) (lf 14027399367)) (lf 141303419314385) (lf 1135006071204577332)) (node (node (lf 837765199679471754) (lf 1153011673955860492) (lf 837765199679471754) (lf 837765199679471754)) (lf 1513271052884082704) (lf 1007707) (lf 1144040757645852679)))) (node (node (node (node (lf 1138823) (lf 981902378188619822) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 936836692953399310) (lf 105015240155279) (lf 105015240155279)) (lf 135804116066455) (lf 9445872513899808129212)) (node (node (lf 9961448974183116652550) (lf 126456320278586) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015777091763) (lf 828750302701617178) (lf 105015777091763) (lf 105015777091763)) (lf 134705543946405) (lf 3457327)) (node (node (lf 6107389979) (lf 1022438071088152588) (lf 6107389979) (lf 6107389979)) (node (lf 105015911309487) (lf 6936768495413189017636) (lf 105015911309487) (lf 105015911309487)) (lf 7315693645) (lf 3219847)) (node (node (lf 1026919682362613892) (lf 1022420481317765168) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 51132458688525) (lf 1153030368875036732) (lf 51132458688525) (lf 51132458688525)) (lf 111830139851395718072385586) (lf 1144016568860000314))) (node (node (node (lf 1220741) (lf 963872586918740020) (lf 1220741) (lf 1220741)) (node (lf 132503030849681) (lf 855787292823355406) (lf 132503030849681) (lf 132503030849681)) (lf 121510733439131) (lf 9445881521099733975230)) (node (node (lf 11879456909) (lf 131955086458956) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 140750240301082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8781695141208057757862) (lf 3473729)) (node (node (lf 14832328853) (lf 1022424877485293588) (lf 14832328853) (lf 14832328853)) (node (lf 4765294659) (lf 855785095410679846) (lf 4765294659) (lf 4765294659)) (lf 7449927727) (lf 810743599364210734)) (node (node (lf 3288670247) (lf 1044959920737026108) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1153049062720471132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007157) (lf 15301640199))) (node (node (node (lf 1646727) (lf 1135024765922148404) (lf 1646727) (lf 1646727)) (node (lf 12550856883) (lf 140748226986004) (lf 12550856883) (lf 12550856883)) (lf 14832853197) (lf 3211529)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 990888685782925360) (lf 1531963) (lf 1531963)) (lf 1049465172316979368) (lf 3375457)) (node (node (lf 990895282853200020) (lf 124805711134758) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1026932878649892996) (lf 936853187909517360) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13577312605488510795824) (lf 819754097153851444)) (node (node (lf 12416589993) (lf 140752723771472) (lf 12416589993) (lf 12416589993)) (lf 14966939791) (lf 7986798647) (lf 138552827502716))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 1044923084547358742) (lf 134702859493557) (lf 134702859493557)) (lf 761937) (lf 3162391)) (node (node (lf 819738705199775878) (lf 9372026973210245202010) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548349) (lf 120959031050332) (lf 1548349) (lf 1548349)) (lf 1941675) (lf 3375473)) (node (node (lf 12013838499) (lf 1022418281489170468) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 8117414170323392626744) (lf 15638077641) (lf 15638077641)) (lf 9445818464107210014928) (lf 918834388467810358)) (node (node (lf 3288637453) (lf 8560136003903971360780) (lf 3288637453) (lf 3288637453)) (lf 132505178579145) (lf 2056411) (lf 1144052852877934716)))) (node (node (node (node (lf 1204363) (lf 9371972905825460846638) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 140748226936846) (lf 105015105872015) (lf 105015105872015)) (lf 1108003719927611542) (lf 1720444884832141422)) (node (node (lf 1187857) (lf 981902378993926202) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 140748227035162) (lf 101717107859607) (lf 101717107859607)) (lf 9003056068993060733092) (lf 3408183)) (node (node (lf 12550627467) (lf 124805308334094) (lf 12550627467) (lf 12550627467)) (node (lf 105015844192430) (lf 6936804524210208047140) (lf 105015844192430) (lf 105015844192430)) (lf 893005) (lf 3441021)) (node (node (lf 88859811084653856798556166) (lf 1022438073504071728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 1153049060572987452) (lf 51132458639373) (lf 51132458639373)) (lf 2007219) (lf 1035940073407561804))) (node (node (node (lf 122887) (lf 112162266251316) (lf 122887) (lf 122887)) (node (lf 131953275027600) (lf 1153030365788028942) (lf 131953275027600) (lf 131953275027600)) (lf 120410684874907) (lf 141304291885296)) (node (node (lf 14027202705) (lf 15302574180) (lf 14027202705) (lf 14027202705)) (node (lf 466999) (lf 1153043560733065242) (lf 466999) (lf 466999)) (lf 7584161895) (lf 3260741)) (node (node (lf 10805747853) (lf 140752723279892) (lf 10805747853) (lf 10805747853)) (node (lf 14161600707) (lf 6936804530807277813808) (lf 14161600707) (lf 14161600707)) (lf 1974511) (lf 11678031918)) (node (node (lf 3825541157) (lf 127558584090728) (lf 3825541157) (lf 3825541157)) (lf 8707854107422429315212) (lf 8389566565) (lf 16107217008))) (node (node (node (lf 1646725) (lf 8855464075059188760628) (lf 1646725) (lf 1646725)) (node (lf 12550824083) (lf 7674674278363839266836) (lf 12550824083) (lf 12550824083)) (lf 1826911) (lf 3195149)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446215706) (lf 104465953980472) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 893003) (lf 3514795)) (node (node (lf 1812127759) (lf 15235268768) (lf 1812127759) (lf 1812127759)) (node (lf 14430052551) (lf 8117459201921619902512) (lf 14430052551) (lf 14430052551)) (lf 141303419363537) (lf 12080021511)) (node (node (lf 385067) (lf 792721504743063564) (lf 385067) (lf 385067)) (lf 999913480043151502) (lf 16577781975) (lf 1144034161046044762))) (node (node (node (lf 13624270987) (lf 139650191573046) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 855780696290361366) (lf 103915996881045) (lf 103915996881045)) (lf 1876195) (lf 3490079)) (node (node (lf 10268893333) (lf 9372026978707803340900) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 999906880153960516) (lf 4094124085) (lf 4094124085)) (lf 1859787) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 1044959919126413348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679563) (lf 1044939579503476792) (lf 1679563) (lf 1679563)) (lf 9445818464106941382832) (lf 1080963975053443126)) (node (node (lf 11068532859376584917004) (lf 1153035863212032012) (lf 11068532859376584917004) (lf 11068532859376584917004)) (lf 6107586579) (lf 14020088513050675347548) (lf 9371756733043346669614))))))
set_option maxRecDepth 524288 in
private def p23851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9268cc5bf0a2a18062f586009a2f11444be468d8dfe1a3268ac037007224d44bc8267134932b629f85788d2332b43484d1397960cb2688c1e31871180e2f5860297b7078c5ed4d0f8a7615e2619c3191a051c9e3008c330e4d342e3928651065531e62f58c790c011a2e0c2868a9993092413546e59992342a34ec26b0dca1bfc34e4d0d83c20bec61c468b8b8611ec28c822d03be0c1424681fd0dc61c443454c3d845a30f2685c24705760a4a684c4fd0af9341e0c2897899db33b40274d0580b2017411c4d038a7a18d2680c53b096933fe5fd86b099fb095c1574cfb8dfe1b9267cc5f50bf2085c1924cf78a6a129a32cc7090cb2013a365c6cb009d33d62df851508f60a24143818105ee12343008cf38dc61c4438f4cf1820601b2677c213035519de38a867699cb042467247018e3a1c042cb465b8cb6013a337c7170cdd33b632f865699d7233422688b88d431c4435047038e221c0c2cb46678e2a199a674c3230445197e38b865e99cf0c941574ce5817601b232dc65b01ca1bd433946cb8cb21c243654ce38fca1fa40364ce197960caa66fc1e106060b7a66ec541044d336e16f86ad0861336615b82af01ae040c07c4cd78bee15241c4863b0b4a110266ac25f04ba318a638c5f50a9631c2356c6ad0d761b52669c5f1178933462698ccf817605aa64ccc990c693336233862299971aec3564cc98d461bb637f86ec998f08b41054cbf997e1c62393c7270d4a187e2f6861f0b1e0b6a662cbfb0e3130e62f88c38998717c408b84630859330605f83fb00d6090a65fc7290d4a2f3a366c23b16b5194e3668653197b1b5c23c4cbb98ae142265cc71d0db132de2e985350c3932d627f85af088d32ce1c485088dbb1b7462c4cb18a9a1422657c1d705a932b639486b099570fc41f04ca9845a0cba653c37f076d32961ba806c994717e45e082f31786097412f8c669943148c322467d8e2a19f2616cc2d009d2f062fc850703d607b45e04c9f895e135a64ec6530d0d326e29285769933169c17646f38a621872276c6f309d9325e29e8632992b176c3194c658bf216cc12e825f18ca1122326c64d0e35312e2f7837d0a36312a649c1e70a1132462fc81e70636152c17685a70c75323e39486cc98b317bc216842b09ca3162646c5f903da049c1794c8b86d22ef25f9c5f917e5322629e8638990f17ac28e8309045a1814642c32f19071c6c38e86b2990331ec28446dd8bd61c9c39586530c9a1c643678c808c9f193c36e4c81885a10ac26f85870bfd108606b80fc847f076411c423b847e018c11d441b8842169420d4c7f8a7231f62f685d50c3d31ee1c58387005531e661f8c778bda174c29a861e98eb12042a283690bbe12e2639c63d0c6931c618d863498df0c7431a4c6d890212140d54c6b8de21872377c6530dde13b2369c64f0da531362fc8c4c98d31c743674c67871e31961c6802a98c70e141c0802a97f32fe43674c6181060d0406f802a98bf144c39386530dee3176119855498b71bac3964c598b1a187262bc483090a00aa311c5ed0c451b2637f86c898ab1554629c71b0e3a1be2627c231189d31465e486f6989f144c61b85550d221ca437b4c4d86221862625c72b0c9a1b3c39386530e3211442ff8587085131262988c478bda187a622c5290a11310e23f85c50a4e126a620c1e7044d30fe61987268dd71c443754c3783be30da167c2cf09d930f60ef8208987702dc12046258c4a30c41044c3984960b6a30ec5ed0c3930de1188208986b1b34619c7290e311a5e37f869698631a5c37f872e985f033c0774c2d8dea196a615c25b0b6a036c158428d807207240b9819285070a0c2cf828c98530a7416940d381aa034c2da4c2784a20bb2612c0f70bc603e2611c24f05612ef62f08bbc984300dc083806c982f12bc1b88c16983f05cc0c846a786061a9a1eac3d5183a0dac1e48339076d30761b6836f076d305e0258c169837012c0e6806c98330c7c2a58322982f06b4014836a982b104c20685b4982701341b8806c98232b643178ada981f17e41914c0d890217d42ec85b4981704ac097828a981304fc0a2828a980f0ddc2b784d8980707246014c05821205aa601c04b02e606b2355c5eb0d4a1aac329864f0e321b4c215842d0b0e137c3034c018be6149c2e2861297ff0ddc0364bfd8a9a0f9a5fdc7290d492fe6326872a977f2efc2244bf785760cb25fac2510515126623f849897e70bbc178859f09ee18625f8c5e30b692fbe2fb8383088d2f4e2fb8bd297db17cc29583830c32167422346b98e660cbc328c6510d712fae08b82e097d32f2436b4be78bee1004234838908812f962fb840108d20e242244be38b821474185860097bb17b45f146a78bda2f74329871917ae1a9c326872b17c71884311858309ba18025ebc2dd0b122f5a5f0c72b17bf1c743534bdd8bda1a9439382dd0b1e18825edc24905b52f66161832c97af0b7c270860097ab17b4310872b0c9a1b3c1be851f17a216442144bd3871210042244bd18bda14e40ef861f0de313b439582cf8e3a1bc2166c2cf00ce0b325e7c5ef022e0b7a5e6c22d0a720cac30f8bcb8d622f263948726978f14741848604978b17543104bc3888e16cc1794bc1888e2efe203840900552ef62408547034e12e25ddc5dd0c75134e030806704851346268806b09a5) (q (ReplayFast.packedGroup 6 0xbd26d8c8e11b6236b436987230daa332c46f8899178b0bf45e24ddd83c62f3a6d8cdb11b7a237a6edc2570b6937662e68db685c31b543698ccb0e620b82312c5390c49375e2a285df06d212ca6eac1850b8612326e9c8e11b5a1b7238bc72b17be1c5a170c6230c42139c2c782e09ba314e43114dcf86d22ef44124dcd8b8e184a388c5dd0a961c42303c4e10c0d372e0c2826a9b630c6412b85dd1b6218d26e4c54b063618ea6e3c30d04a21b2c6e14dc5861a309a528c137026229426e1c30d1b4137061288d2f184d36f66de887a9b7f0c1c5fb48439a7a180c18388429b7b112c37e83090e4a19446ddc2bf065936e609e82f497f32fe42164db78bfe30fc3104db59a5e0bca6b7c5451add36ce2e484989b6313f417a813d05d936be2e0884e9b5b045c44c4dab81fe03da6d4c19d0411369e62d8c9c9b4b177c25a4da3826e0bca6d0c25105dd13ae275842c9b3f12ec25a4d9d822e0b842758cc29b3716e469e4d9988de23026cbc24b05b932ee35582dc835f07340d747298a96079c3944127824e04941748cba9b2b13ac2184d93845a0caa6c8cc350859363e08482d29b1b01841fd4d8b84a20a1a6c4cbfb0dfd361e08080f69b0b19bc32a4d83861e18626c0c123194535fe0918d7885bf0bec0f082de9afb048c5f94d7b85ca0c8a6bcc38308ae111a6bbc2510b691b2e17981e7064d0fbe36583ee84db0b0c1364d758e5619342ff4d738a2a16fc2ff4d7188b618625f9c31117e535be1b483dc9adb0cf41a74d6b8bb2150c3194d698e56359e3268d658a3a0c243004d638da61cc43104d618da610aa6afcc3f0c0105de0bb818e9abb150c2ec84b90966073c26d4d5b839e06a26acc3490d5e013a6abc5270b8a18426aac3110645354e03f83e09aa31b143854d4f8e021caa6a6c2b90509195e36986569a83149c6a04d4b80f602726a4c64d0e19351e2dd84bd0bd1351618682f29a87075c1654c3383ce0bb25dccc33177135062e284989a7f11346774d3d88a634ee28d85fe9a7330d42ff4d378a92325267bc45b0a56185a67ac52b08b61842677c37d085133962ed846f186d337e1a983ba99b7076426a4cd981ae03da64cc37d085931ce20d8419080a03da637c1d1031d30de2a4863287bf13ec1ef4c338bce2e325f5c33906d52f6e2f58cf497af17c466d46258bda18925e6c1e11a6d01fe023807e978f347466c4bbf8bee2efa5e2c5eb17ad2f0e2f68bcc8e5317d464c43d5809a0f5238ec5f917851c5e2f88bea895311f425447158bea30ca388c5f518dd1c3e2f88bda8e1311f467b4707809633ba382c1d719c91bfe2f88cde8dfb17ac5e346f58a6630da374c5f518e51b862f68bc485bf17c416f448b88f6122a253c47d094d061e0188186869300cc1a4434b80660d2a045c02d011503ce02080f2812f00fc04b419f8086067a074c02f01d1039e01780e681cb00bc072435b808a0d6a1aec04506b918862f686208d131c7434446df8e3a1b82362c7290dd11afe37a86be8cc71bd433146bd8dea1b1235dc7090d7919c638486708d1f1aec34746818d761a0233fc6df0cfd13b637f84ec8dc71bfc37e46c78e221c3a34dc7110d351b0638886e28d5f1abc36046858d5e1b1a007c717001d192638a86488cbb1c5434245978e0e165a32bc7050b2d013e32e804e8cab195c027464b8caa013a007c64b001d1b3e233811705ba16542f682df09d6163c273861d0e561c74367843085b717c416d42e18be20b8216ec5f105b917fe2f585fe8c0f17ac30346058bd61812216c5ef085910c62f78430885317bc214442b8bde10aa217c5ef085d123623d848c9a0717d46814d0189023402692c3f11a49346e2928d1a991317d46444c978bea325a66bc46d19ad32562fa8c94984b01246124c2f806e30ba210c0490841309e2fc8c26983f072460f4c17839e305a603c1db180d06a602581a88357012c0d541ad809606b20d8c04b03610dae026836a8c6f17d431b46358bea18d231cc5f50c7118ce2fa86328c7717d431d4bbb8bea2eea0d7c04b035d064601c8190888b17dc22244438bee110a17ac5f905e911262fb8448888317dc22044478bee111a5f6c45517d918562f9861482ff12140bf434389060d0a25cc481097103e602480f881fb012407e40fb809203ea04ec0470139024601a809081df00dc07740f7809203da24dc47f0935127e23f849e896f120425b44b5890212d2259c4810965063e01c818e832f00e40cb41938072064a0cac03903290d4601d8350869f00ec1a7435580760d521a9c03b06a50d5e01d835685db17e417642ef8bf20bba178c5f905e10bce2fc82f297c717ac5f1449d88fe1272250c47f094118662f986188c2f17cc30b46138be6184a308c5f30c21347e01c8d1e996b17dc65a4c6d809631b269bc303022e1aac5e749ef83f207d44f746498c92003a03fc09d00fa01fc2844d35846608b44124d3386d6120c19f85b49a6316d40708d2a9a5f14040f681eb0b6a34b62018405005534ae28084ff010a315a694c15d02ae01d404844a98a6a12a2693c519030a07f2692c53f1a470dfc1f14d21958e29541338ae49a3f015400d81929a3b012402582b695372a6c539815f1431346e29f83f10af932e629f83f50af9327623e85370bae327238dccb90e3532760ce84a88e4f17ac39346a5993a) (ReplayFast.packedGroup 6 0x14fc1f0804d0c5e1494421822503d2079c0f2850500560c8c12d85a10b6a102423845a187e214941bf8dff0c810d7e31781af06fe149429f83d906be1c1425c85a10bc2142410e83268e0b0a6410f832686bf18bc0d783f10a4a0dfc29f8930835f0dfc29283f10a7e120423f85af0b4606bc0ed84d706e236bc1ee41af87e2149429f854f0af611fc241837f18b6383c62d848508fe075c0c8848106fe381c1f1862f009a06bc42183910c820d7c382891d12e6263c4c889210062070401f8e12923b166c0eb848106fe381c1f1862f0c8216c41af804d0b4616a46998d75076a121423f81910722010c48e8927139a27544bf80a5006606d41f7491d80860dfc42181d7009a02dc1f1862f0c820d7c03681bb12390d7e1bf835f19f2307248ec1d706fe0f8c31784810c8201340d785a30b6216a42cd839100d2041c0848d331aea0ed448e802f12ca384e1f780a5123d3846083828a9c1f0eec1b683529c0f168c2d4848106fe0f640588e0698b7075c1bf88e507c1082e1f8852506fe14fc251820b07c20f7462d847f0b5e168c6d7857b03ae23926d7c62f03b6135c5e68375083e0edc3208cf988aa11c262dc3f106fe14fc10583e107ba18bc25185250e2615ec498c9310be61902498c1db0c5e011c421850900fa087404e8327064a019403080ad053a0a5c17182e909ae0b541de85c91b6a16d421984708e2702c410b8cf900fd1bae70284d68d2b018c03082d48c131824320420b809a128c1bf852507e214fc498857b0976076c1b884d708fe38141f186950bea18f4314850900fa087437585c904162fac699826f0941082e5e6807d043a0774049804d06b20dfc42182b918b607ac2e7809d015a0ef4225820b0b7217a4389870d0dda193425384dd0bfd082e44d82fb0416204a5e6c29b02060b4a348c4631799082e29b822d04161a4419546eb85aa018404e469587e214fc29289310af60dfc251837103b6135c70283e308fe013442185e5053a0a5c34a85f30b8a36bc2848d2f043a0c9234ac4a303b60dc426b85e505360a741ac84bb0dd60dfc70283e308fe0ae434a8e110a1208747074e11894617e42d5841d17d622941db85b90b9e0bf422585e91a92180a707c7090649316e696841c8e1301f42828297053a0134421809d00c202b416a83bb0b9234bc5f5469586b21bac04988f5083a16ac28481dd043a20a411686948dd7174c63b8c5b0e111a5629b820b0d2a1bac2e784a68bcb0dfc70283e308fe013442182cd05a6172403081030bca383c2d385b30839383e70785a10a12087403f4e0f883a16ac284821d1a5e0c822f2c2cd0b922fac2f284a104de36bc3204e0588fe0dfc31786410be617142848e05059a383c5f585e5094209bc6d74e0f982a0b9c1914e058be60a747024c298be60b4c6148e05852e30546d7493189460fc4292837f108614fc2b881d71262019403080b1016e0b4c61483e307760a5c3178beb067219046ff85f31c0a0d4a498c4a30a4a0fc429f893106fe17d4317862907c6381e10b8e0717d60eec706c0730139382e03482d297d70db45f54e0783ae01341bf884306be01b4081841d0b3a16cc2d78e069c131b1c396493183ae0dfc292853f0c8217cc49882cd05a6171c0838939090a11fc2d88323061e064414549398a12083c11c49318c82075c02683f10a4a0dfc4218931059201b422d8c1c92630a5c14e86410946075c1f8852506fe14fc16a80691b5e0d8c6ff845b1ae92476498891d126e24e402180a500660fba703cc1511ca0f8a702c04d08fe126c60a85090b6a05d41f1807d1a5935d61b185f306fe0edc47283e31aea30526ffc6090b8a0d4c1db4daf8be601346998beb0c120eda6bac47f06a5239610b80b10471210e01d8035077506be14c8213035d1b7636e845708b210d44728e051aea237c2258daf10861c645e486e11bfe36f443d4d7584a20c3417981e711be112c28e85b91aea37fa702c4690db9380e3118be997d211e2472c8e511c138062fc825717e137fe6e888189bcf095c6f34dfd820203ea6fdc0e70cde19e250ac15f142937e62e3830f04a2184c27b82f28dbb1b744654df78d121aca472c46d11c937d612b82b091cb1b7423788e49be71bf46dfcc831b7d37c62dc86029ba715246f04dad85de0bc42d384fd0c69366612b831905dd1b7622586dd1b32116c6f88dad1ba537c66cc8dad0daa332c6cc82df113137be33186729bdb092417c82dc9bd701841204de7862e079c17a4d999b321b74225845b0622379c4708ded0c8a37ac3094ded9ba60434188859f05e6079c40888b70b9a2f526f5cc011ba6043427b82f304a209740ca88d3109e06141828b2c9ba7374c2164de985160a1c0b982b9044a08ac1984de78da61cc447086e10c4621ec29c8dbd102137962e686208e530c6c3944dd386fa22da6dec257062e36e265dc117197536c628d86049207035c07c46dd91be240c22586dd1b32374a36ec9031b7a366436e810d1b61378e2c684e5085136c612b86431b62376657e814905dd36c622583170b7214746438dd9104d1b7622586dd11c1240e212844b0da6240c3238db09b9f0aec12382949b73079c6dc8c3292071cc430d84711bc632dc3708623120621ec29c8dce9bc71cc439186230c4213742c185fe99770bf465d4de18bba0c6431a4ddf89fa))) (q (ReplayFast.packedGroup 6 0xaa152ccff065d0a3629885cd188d001e0208a0b008628940228a3f054a001c14f8a35051a123c1b88416891f17240218a25008a24a451f428d985e281c0218a25000e0a7c51a82a5008628943af826714460a3424884178bce291a003c2a5008a28fc3578007147a1edc2e4848f082e291a003c92b140e1abc0228a3f0962105452282a50086289439a80070ebe012423a8a1f1482040405e806d1836072451a82671445001e004800704c2171c07387c70ce61afc1a4839108a6290c50f845d02622f4a495c6af008a28fc1528043144a30bc13e85c9146a24a62f38a47039e327a3dbc33906a51abe0228a3f09621054522836f08ea2902258c043144a011451f8c17148e12c4034806b0bce0b4c51a44b1808a28fc0218a25182e291c07e82a5004e105c2e48353147a1edc2f38489146a09ec51144178086289435785e714690aae1c483e2854b287c0808043144a011451f892b12520a9415584b1078203da155c043144a011451f892b1252361c013802501b206b420b806b06d50a9650f8101008628940228a3f125624a415382ab054a0a7c61580f9082f104420b85b4984b07340d6498f984a263c07b4c2f81fe30ba72bc173031d395612e81eb05d9356e25c8d5b0965394e25081d5093137fe2dd8dfe9ca302dc05f83ba9947048c22b8ca29c9f02bc6a545618ada15842844c658b663192726c50703d607b45df4dc186322eea385cdc10e15392e1c184409b9b148c2c0c30f1b9915fe2c084ef0afd392608080f89c8f16cc219843b17820bd2629cd6518a63172722c5dd1bb5390e235863a8d8b1b1438c4c6588920e3c6324e418802106271fc3690bbe106271ec43b1945376e2fc8dda9c7718f430946df8a320b0c0c286de9c73074411c4e37849e178c1584e35817e08e2719cc4709ce0b6a718c5e91c5f1b1c37d4cc985863322716c25705d931762898c5c9c57131c29d85769c5314f464a4397872e0802713c37506ad389629885929c47078448e4e21986a10aa70fc2bf1a1a387667f832a9c3717d42ee8e19849e16d270bc233065538560f082da9c2717842da4e0f82e606a269bc5310b9a130c69b8c469a9b1cbc3968cfb0d8e12342f481811a99381e2d382849bd737ac39745e58bca1cb2702c4c30dbf123436f85e89bff130c24546df8dbe1c326fbc0bd02d537ae37185549b832f2430e4daf8b820c043004d758bf2370269bcc510aa50f0606d80d90b690ee61e084f5077133e612e81eb05e53346002808a8d5f040c0e6829f05a115761bb83fb0aca1574284468384f203ba31cc52109ad0f962e484a087bf0f7c1f245518aa218e4589419f833e1a0a332c3490d5e199231cc2330c712ece0358e0a96c302fc1fd4a8f97da0fea31cc5511a6e153c5478639143e058c0b28a9f14f2108406b871101f22ae60338dea8c73153c11d854b042e18e2547cadb0aa32d846b58cd11aea1544388814902622ecc0b5810108ea2ae40b08a8e9767153c0328063017613646c78dae8aa333445b08d6b0a9e37dc03280630176136467c8bb30aa2179c5c38d8f0bba30da6fbccd116c235ac66f8d750a9e05ac602814900ce13641208daf976633e42a88b9906522e1a668c54f046633445b74d7588ea35d2691c5491a4535d62398bae976711d45d94cf996de11d45b34b619a6e35ac2a780bd02d601a403383fb0466090c5b04cdf80d205aa5b0c39116de11cc5b683ab16ba2d841a48cdf0ceb1abc33a4cdf88e62db40a1813114ba24e45554b61866a0cdc1b58b60994b2fec62dc6b10659315605d824100ce05aa402c50f100930a60358240983b17842a381a70969303e2e3861897db0ea41d98508856b06fc018804118590ab615a85a7055919761bf83bc833f19740cf420b815a082a06ec0dd0b69263e15285b492e70eac1a74939818e0392498c66f01c9025e03780968c3f2f245fd861e924f1acc3588bdf1792187a354c5b10b460aca2c9c5f10b1613b4354872f0c3d162e2c58593123b311c421cbe105b5201662a85fe8e13074c0c84705848e0aec135468581763012027c03b19490036616804f0cf61a14079800d06b51826249835689570c242fc85f306bf0c1417d883a841701cc04841af835e17cc2fa8640835f0fc429f852506fe0d7c1f181af0a1201f410e820b0e0a0ef2173c4010839082e225853f07e214941bf835f07ba0f8c255857b03b60dc40d78509123a135c173821d03ba12ec1058325057218f446d8609190e2012304c2fd0b72182430145e58d8e17a2173c21d009a0dfc421870905ce0b342f285c90c5234bc699491d8a7e0fc41bf835f07c614940d78509043a01f41ee84ab0af60dc41b284c719be1c16056809c8dd737dc19546098e3e1c643638bfb0bd216862c782da895714fc1f8837f06be0f8c29281af0e250d7e0d7852507e214fc1af857b0e260fc429f837f07c20fc429f852506be15ec0eb862f035e0dfc25585a105a6018460789388b430a7414c8d008957075c317837f0c8217cc284820f0b42381425545a180ca08e2255c37f0c5e19042f981d7095618246148061127112ae1bf83d5076e0d8c1a9435f86fe14941f8853f03b60d7c1f083710dd60fc41bf853f06be0f841b88571035e0da41b284ab095e0dfc29f862f0a4a168419285f90a120b8c174864117da11c22d0c3f106fe) (q (ReplayFast.packedGroup 6 0x8e2793c0b701213c960eb823894df284c537816515e129ce06b8e9e943328645398165161929b65728a6d02ca2842524ca9715ca05845364a05949229540b28a04968b018c03082d290630afc418442795462d1c2138b449e470c6c726c1e705e131967268c6505e53c8618282c3167d19ee2d284488baf11f42eb819d0cf538162868e049e3f075c1694f1d831600aa752c3171d493c6e7298f0b069d3c6619d834e8d971b2c1774f178976060424d4f15839a06aa6a9c4fd0a02141c6a94f1383b2090a413c233045a209a788c4bf11f93c3e16182bf10653c3605f824286830d0420544d989b2126a785ce5300d60dd40c7849a9e1338b427e8bba9e0f144c1004c6387720ef401d8c629e0b177473a4e2f98ba38bc7654831858620c2781c2d305113c0611480b104853bfe7268c6505e9394e2508e53031d1bbe37786f69bff130c2868cfb0d1a1b8c6ff82010736156a351c29304121a5c3514b2f965e07ec4fd4e078b32381a77ec1a70bc2307415784bb057217a277dc4bb0aa93be60f38c26999308c46644ef78b7e3bdc7178ef29def130c71e4127870614940934ef58a2a16fc2464ef389863b2a633c5b304aa319c2244e3d8a6638f2221ceef082e110c22284091de30e3c0154eef880e0e342204ecb8ba23b2a776c03900ba00dc02d82d3050536461be84511b2235ca775ce1105093ba6014833f1ab5179626185e505193b9e67c81909bd7148c37485990c253326298850d051a130c6f5469985f2061470a8699199139b62988305046639b2693c305045a077c6934ee59bc213f47664ee385fa078c68c8cc51871327625e8c9c9d8b1c642738ec49dc3119c08b86230c42139c272858d17ad3b7e3008c3f0dc13b7612b82f29db7145c28688b69c6338c42aa4ed990920df441f4ed18d1e1c926afcd5f188d3b2623388ca9c2b092417f8e149cc7130c73143ff857a17442f440cb87fe032a547c0b9151d36d62fc8db4824f17e409346f18bda1bc2281c5031da109c608382708dbf170c36f4d2f8bf234ba699c04d1a653aa617c8ec89c7b143c754461f85f6187a709cc6d1c25162e2198e3c89c7138c2c54c4f8a66313a6adc5431ab53b5e2988c7c8dbb117c36e4ed588ca1b826a3c5cf1a8d1c0605b8700801b07540064eb186263ac2753c30f1d4d39fe07f8e7e9cdf176c7374dff8a1a37fa341c1070d0538ae2908e2a812f028404b4ed383a20642254c5d309511c1e0e587068dd314f437447158bba1c52707c1c91c1d001e01f80068f6f0db43db4c1f8072307a6adc5d91ab51bc623e86f118ed3b4606e808302513b3e17c82311d913b3618c8e2c9d6b095475a4ecb857e17a2664c5bd19913b2670e8e729d8f332c39286029d8b2fec16d4ec38706115c2224ec19d1a12ca48ec4dd09c22472749c5e109711c060e882428d3f0ddc2b981d909b519ee380869f052500361ba8e92800703240794001808a003400180010cf603ca6d9c18f1b66064235dc4f507c518262a683e086930dd4304400980661aec32c800906913afe0588d4a9d7b13f428383e69d7708742844bff83b22ffa75cc0830102142275bc0bf03b215cc11e4eb584a600aa759c53f06fe14942844125824a00aa681c5db1a0535de2fc8d769c3f0bec70f4eb188b6303a757c11f0236315a756c52506fe3494755ce69016201fa754c2310aa9123e293848e9d4f309c2e384f70c313a9612b8c329d47100423584409d43105407c4e9f82060a6c07b40dd81be037274ec39d1d3301bc74c4e9b80ce018c0b54e998142022a74bc373075e0d3a74ac56509b5384e01281a90356096c7094e938926135a748c33706b53a3e1ba83529d1b0ce41b6834e9d1702a41cd808a9d1302a41ce8e8780e2022a742c5db08de39d2741c1db00d93a061e080f885470a8c15485b49cff033c07c4297853a0a5c2da4e7d80260064036427b8022005c036426f84f609bc2da4e7b873e022a73cc33b06a109f60ed84d684e303bc138827d0b6901e62a284b480ef01dc03c85089caf072472b465b805e196a73bc3c707a6142273ac5490c7539ce17c870e9ce316e43004e6f88de372230fc1e10c3d39b62ea82bb19c2311a735c33d06a933ae7358ceb08a622c2735c44f19d539a6108821b0a11399e05c83a900f20242732c0c704ce039a06dc40f01b603e235ec1ab0042027232bc1db03a6126a001c6bd185a000c1ad40cb8192032c32b842e97ff02fc5ff497386e625ca499c07b18ad24be4978977134a09a44994e63897e2342730c1d31799397e13280e690bf194419847e98fc631dc3f4485d88fe120442e84bf10bd39760708c56926b15c426840ad815a3832497ce5d126a098c4974e5d84ca099c4bc4e11859a38441694e5b806600c44bd4e099c1231da074c6550cde03a272cc2790d7d2486021803f124125a64b4847512c934de034806b05a933fe2868d36993f22d425e88b2983711fc24081db09ae01a416a46bf88fe121435f469997f61a6260bc48912c12f4e08185a30b5e107c1e4841c948f18bc322492b9256259a520c47f090a07540c94a3f88fe120c1a94a3d85720caa372c5d7193a0674372493d86e60d42495c47712c924a64bf893d04ce26b239ac37306a51afe0e981928d5f256c4aa8267125912c60e581aa892318f464b448f8b8a186220bc121023a) (ReplayFast.packedGroup 6 0x2262817c54907b940b61c4846d088140ae16190269a73146c226858d0b0634e469f50298db21b5c6348bc9030e163431050279a263792812c0bb04853a0e1bb8e82a0470b0c2de85e8a043113c6b94f1782f20aca6b1cd6308591c162bd857f0a461902106c1cb02f208340d443ff8b7a1a6c36387051e2e0ffa542c1611509067e063819ea03f19042bc4d679ace1c327a3c30516f52f061bf83f1076d1c7638e8459178109ae135871e99370fc429f8c9a9963079c65845539e8e154a679cef519e635ca80ec0c50cb530e617e8c38a03716e47abcf571a193fbe1be84ec896b310c72b84b498732f7c3268c3909c218020b6c1b502d93ebe23f8fee9f3317e47d74deb8a4a3e626eac5191ba9327631e8dea8e3b1164188812305e6167c64e871c9bd307946f44d4d8b7635321d1c37d089a0e8a80cc5a508813e262ec8f88a02f0fc41ee501587d20ef2809c5271f05327627a86188d8b35cc3628c9ca0232f7c807c1e305b5181e303900d8d6636ea805c2bf1a1a0bec6524f2b89763caa1a8c33906a140265a28c04a00f14fc1f045918b2234fa802c3eb0a22155a640c53f190133fe23b8cfea007236c64e88128c2b171c30a43ff8b7a0ffa7b2c53b1ec93b862dd851709192f863678be11dc10a5615f8294a00315041124fff8a0e08920cfcd8501cd061e2308d3e82db05b40cf8186885f16442174ffd89ea13ec2bc44b78a7612da7fdc08d070a0ef20ffc68d03fd3fe62908f1d8b923c726afc91d1abd313e25f819d189d19ee23683890cf63e92659c5f7071211a45f28cb3043a07945fe8363082d3fa629d8fe884d71a6c13545ff8a1e17fa6b8c52b1ae13fde1b183429ecb14842638f649feb16643744f659eca12da7f9c5230b8a3b0207ec3c101f9181e5ef864d0c0e0b6a7f4c5211fd139062358e409fe317343794d519aa2351a7f7c48109a227727afc5e11ebd3fb631e8714981f0c4c6074feb8b8e0c4c3094fe9898e15e27f3c5490c693f965f3813117c9392e22b8e4a8933148424c4fe3869a0d0a778ceef1de21102719cbc917f638ca7f0c121071e1122254c4bd09513f7e1c18ea28e1f0c0438744d9831e3c2c26c425b84b2096a7eecea309f632527edcb9f0bce2dea713ce2706ae0dcc2bd44918bb611ac2484fd98bb616d2343c61f0d0d3f5e291863d0c211bae16185cd0dd53c767c18f1c9f93110409e84488c6f18dc7e4863a9b53077c1168da89fab100423584489fa714e47d64fd182462f927e7c039006e0a2a7e6c45917cd3e6e2e384591941320e6418f9a9f9711b473a4e438bb6390a7e4c53d0c8d3f1e1c484489f8b14d43784ec18a763b027e1c5df1b69328630a8ca10c313f0618c8e849f7f131c6eb4ec1898e3b0424c4fbd822e119c170842a9f77075c6c74fb984a2048c3654fb78a7e0fc42bd44e38bda138a7dac539188d3d0665a8f41088d3ece38c8bc905193ec62f08d009787048c6f34703822e119c35346eb860a2f0a2cbc3051a4e08b437544e9822e0b7a271c4e30b2e1c0c665872d1c65138e27484e29d8f0c34752470f9d8e1c3a7d7c54119253eb628e83091abd3ab67568d1a9f57149401d80351f313ea62fa854b19253e9e0918dc2900b08c44024c2980ca30a27d2c46d186d3e8e2958fa29dcb0c347724fa388b60c4430b4fa199060cb25e0c123178132562358c949f3f2e7451c816515153d0620384091e82142232ec52507e219727cec251061a3e327cdc3091b253e661f88f9786fe0eea7cac37306ad3dfe1878f7e9f27037475c81289f230bec16d4f8f86223a927c0c2c31f013e3618d8c329f17093c07682c9050d3e262a184b29f0f0be41618ca51ce53e1637186da9ea719447a94ecf85863b3a7c1c03b007212827c0c3050d393df623f8f7c9e3b3c7424d4f7f86363be27becd7704a2100c6da849b023e062c6964f7b8bb610627bcc65106593dde057807e9eeb12ec6eb4f7394da18bc56f4aeb93c22bb41cd8aea9ee3048c0f38d449b3f14746b2822d03be367c3904f6f82460c340ac4f6d898e30727b5c541064d3da62f18d2e9ecf040c6574f659d1a12627b1cc671ec313fc2da4c4588fe3112633c25318cd3d7e2a284b29ebb3ad42da4f5b806a00dc0aa4d4584a235127accaf705ca2bba1bdc37b001d3d5e6628d649eab012c02684b89ea708c41974f51821a1bfa7a7c10d08552076116881c9e9b04342174f4b82e606aa62ec54318b939062ed8e409e9315246e04e179c2e35927a3c4e507453d1606380e69e8712fc2e785e89bbf095c18c8ddf1b81385e39286511c2d3c2618c8f089c2f0c2470b4f4183d2079401542018a3233ec3468f4104020d1404383b89e831464245410b859203b407a810a9e7f10042da425b84b600aa659c54d19653ac61a983b89c0b069c15746fb8bc2069c159468f89861a3a373c52b1d611a3e289848d0dce1b0434786fb03fa139c2aa4d9f8d1a080234ec513030a130c702848d0b1e1a7262ec5330d2e1b8c37a8d9f18b93cf629784bf1c5d3cee34b86e3041215546cfc1991b3d3ce62a185d909692f5e07c82b294ef045c5eb4a1d962228740b28a769e6f08cc70f4f3584660cba5ddc54b063a2eea799c08f011a0272798c38908893cbe1ca855689370f9424d8375069d009e01381289e5b06144804f2b8bbe3402794c06700c2)))) (q (q (ReplayFast.packedGroup 6 0x4562e381150233230c00785c702323f0443e4119801e3e742e38277057e1f0c46d8d512005045608a800f1f3a321c237880a822b003c29e82771ae61c943288f9d1b82321c4008095857e0c24196408995ee2c3c3178b0c801f02542e388e30112227418185b7100a046400788bb02de233c22b811482df09dc04a85c711c632fc68c4115812a09dc2e388e3011222741818d190e322fec00788bb0b3a3d445f740898b6e025440285c711c60224470800f117609dc1868115102a14546b283091b3e1c840438cfb197504660f081df113a205418681159d4a21fc088cd671d95022604a85c711c616dc08881e103be227440a830d011104462db85c704ee025440282330222003c45d88e30612145468c872119f61a34371848b1e0e156c1a2808707d23e5a088c095001e22ec29288e1046602542e388e3001e22ec29288e104ee044444e83031a321c6464787210dc6078428a88050b6e15542ad84e507d2080422584571986233a088c0950b8e238c00788bb0a4a238413b85b70b3a35fc18688cf0112205422787c681133a9443f82bf1c2d003e1c88277012a171c4718515100a16dc2ce8d3d0e421c7c67d86c71dc2122c0c0808907da0e6c4628111001e233a088cbe7023205ba007c5151a7a1c8467d848b068e3b8438f86c70f9e1f2c2318d391b2217a40888115095219540c1800e82df11742348be51c7e04dc46e82830572351a044c80504ee16dc04a85c711c634f43908cfb1dc2060436485150b3a02241d188cf02de0464462846917ca40fc09b813b113a0a0c71f82fd13ee27d460389f88233190408c416f97ce231208cc151029227aa044c277012a171c4718515100a16dc69e872119f6122c1a38ee10e322fec229855307221f3c3e5826119062d8c22e842502de07ec0b88281027a19040448aab023229720b8cb4f16aa15bc5a9416f8b8e154c04a88e308a620146418b630c8217245b5869f04ee02542e388e3100a16dc69e872119f63b840fd8b9f02922c5208cc0c701ce19b433e8649023205c40b782fd05b52dae13b80950b8e238c40285b71a7a1c8467d8ee116d605245854b6b83f62e625b1cb6316d62edc2b98bae96d715c42ba8bac96c72d8c5b6856f16d5320e40282770b6e02542e388e31a7a1c8467d81f71dc1154e13b80950b8e238c28a88050b6e238469e845307d61c8467d86c90dc63b842ad81f70aa5129e29b84a698bf05d40f74825876e05441dd4821897a2372402c277097a025446e80951eea231238dc71b08f11f1e261853310091f0e2ce846f1c7d1c6e38d8d728c4b3824765409588ca02522a3c4671179131629f83dc8967080c05381fc895313140df8ef487270d8c1ee41338a62317a04ac5cd012a1884395864d190502562e3809504ee0e4c67f88df0266186c32087c90f8a112c1868d8119d60fbe64d865d1a3602dc11f43938266171c1c98ec710f90e4e2e382770b9a188439686c70b6e0afc7658d470976230c6eb88da812b04cc2e6861b04ee17242e385b70b3e12a404a82050c821884259872d0e621ccc18b86c70c9e194443e8479057e3b2c77983e91a8e0cc425d90330a8e08ac38240958952171c4098dd10e661944398864f0e5e1a5c67d85390f861f1c2e6827708f616dc66484790a32077c663822d17a2025419885e7058a122c1c983ee89672e8c57e81311bb112a62e682770b6e14546db41338266402c370872b0c9a171c641889a82673794395864d04ee12a468c8d73089e112c6cd872d0d8e1cbc67f8133096612f417e8896896709dc6f2872f0e5a1b1c254872b0c9a366c68c8d730896113c67f813309760bf42ce85990f161e34435888d112622645f7853b1a02048408e84b3034a0d94015413385ee09dc28a8cfb0b9a16dc2ce85e91dea122c15c8181068a0a0c17e888d11262264292838317de04cc1df44a99bca1cc433f872b17be1cb4363872f0b8e226c41084a911b615142e386250976375c461462583c6171c2e685b70bd2230c41281990c4a381423483291bba2332412c5c7118616641b484b889533794397872d0d8e1cc433f85c711362084102887d0dda186c13b859f0b3212a46a381990572339a410c5c710fa1bb413b859f0b32208446d84a91a8e066415c82b3118603c40b3810d022e2f9446648218b8e204c43e8c8b1185151e2a388210a8223622a3c53b0a8e209281dc46509cd32ee81d848a8b43077c16744e78c46188427385a0885710ac2ca8cbaa08316648208fa4a08f04341524e4186c63902822c06519bd3cce1f8837f0a7e34941ee8f330f6e37aa81dc3451bd537ee0628dfa990716dc6b248d5857e320c6b242778b9209dc40788d50b6e3dc61848d65045a32126b4c46d1f8d09de2e4827711ae35a45dd846f117d09de6b485c911aa16dc13b889505fa147463c88d1177a0da445f42778b9a35a42e488d50b6e09dc81d88d09ad3172443c8d69118e402c7b888949ad3172446a85b7208a235c2338d690dc141162e488d50b6e3e747ab88949c0b167471f4277862e3a9413b8e04a0870bf43014e058b3e166470250419f4e18bc81fc59f0b3a0c3409182f30a0e112281ec5251f3140ee29a8faca0733ca466742a585be0bec11682a491ab17242e388d4a06f02bc04e4be185f62f8281ac8d3097a2362819c8df09862352818c8111f3a) (q (ReplayFast.packedGroup 6 0x25721bac14912dd0bfe3268d1884fb190413e89c113b909f613e868b11fe11fc240848518360bfc76989350b62166c604896e85ff076c5b584f909e21fd213ec27d0d160bfc16389c108fe12043d2864113ba0dd426b47a58c8209f417f868b058e27043d28b6b13b91e9627f84f10776275c48d8cc9139d0bfe34589c10d7e306c18a82ff061226da13ec68b13821e94032847f09021a5413e891900c611fc242819112fe07ec18689b68f4b1e9434582b9138223fc23f84811e4a208c11687df103d208e27c847f09e212044d081db09ae0ddc3fac6410af91f7e28c882910460c2469347a58b4616c418b8d1d1bce1a2c47f850108fe36f46e281231d5e3eac35f87710fea1f943ef87a5030a345a693ce711a92351a664c39b117533160578c048d1733246938cc51156270447f85b108fe166c4ce82891a7a021c09c82f7062a379c6a88d5f12021a2c4144d5f97c617043908d9f19f6375440f4d5190c221a43ff85bf1b3d34f66628cc91a4e10ae2158958933b22ac0a7814b12ce25bc27f84f108562684486856f077a26741ce88ba885710ac4aa4d3b839e06aa693ccc9138223fc4b6857112dd342e0a0828885ff11fc17f8868999333243548d018202333a67fc2f50629339e03280630be1332632088ff0b4613e42d884f10afa02f466482b319c704040b54cc989f211fc27884810afa15e41bb81cf09ad331e4cf897d03ee245a456c1bf038625d217fc8ad1e5a0bfa662c8ff09f211fc278848510ce145c80f49c1938232ec3548641198a04044b74cc5999e25ba65dccbb11fd32fe0fb8912997712ec655c4f109f2407a4e0c4bb09e223fc27c901f0c82270447f84bb09e213e42bb8867130212244e78bd386e628fa4e0c8ff097613c427c86410aee11fc24088fd17a627442528993053227025e9c47f017e075c2d185b10b5212042cd836f19c62f4c6994ca99a163462641ceaf05e51aa62d185b10902121415887070d51305e60b895485ff0bfc4bc4905890a120c4824c598b9e38c247fc64511fd301e278859b028a051c30c48ff88fe1204268844791fe111a5f8c147076d24fe4c089af04ce24fa5f7c47f0902019403184d4929b14bc6294905882e32d247fc9dd098611fc2408f1091ef168c2d88217042a0aba455c95d12b60ca44ac486788fe12147694581826e1862223c8f710ce111c455847f11fe120448284f1097a301c322858091ef111c45588f70c86098423f88ff090a06541828185062225e247bc47f090223da223c47f0902111c47bc4d117dd111e5f8864304c20bec23f88ff09fe16bc2428195030a25e43078955025e111c47b894c97e3219c5f88c5917de0c4c3214bef88fe23fc2408bef1209316623f848109a123de08b88f6980f18fc7d74bf185f611fc47f8481120a12f426889b69267035c4994bef897a27725d6c54506d23a4a5b5c3770be12d8e27b84fd0af12d3e0078fcf1ae92b1605d8f2493cf2b1456b81f713cd2c5628e8e708d7713bc35d474b845a08cc3a5425b84b62fc2581c5db0802108a368c3890da127de2a4837f07cd27d6634864d1a7e161c376491d8a7e0134023837f1955236e2a185d91ea9210e29f84f5078a15da409cb11094a2c0a402c50f1f6639c22d0c51d0b41108e024804d08451f2e2f182590b691f1e23a8af48f8739a403f4727819e36aa37fc10312051a9673986a51a4d171e18181e10a72171a378c53503c2147c37846ed88a234ea368c54907cd1b161b7836a8d3f1624300438f801e17dc27f838f1eb911262fb8f61089119f600785f7080211ac2ed8f631fa910ee2d2843b0c6519261c484468c2b0c4c30a45f1890211fc26b45c78e4e171c2c488428b8f311c2c187268aa7148c7f544e78da61cc436a8ccb09cd145e0ea819089db073470844a9801e0a2c14381d31b1d129e6478bc918b110ae0fb890886b301d401543478bee3cfa140c1e11f2109de2a78644840316542c6858705fa24746af8ec50c01060e2b88db282e3003c01c8037051105be007805d007200dc02d8f0282330bec654411586fe405a04ac53d063e390a007c16f04ee02542278d730e32323c38f86c70e421bb408a81191122045400782770b6e16742378e851c7e3dec44b83590b9e12f42538ecb10060c74435411988c6113c08b842a812b003c08c809502de05c413b82fd1a321c94328832d057e21dc18e8e85117904660b780950b6e04640b8c16f04ee003c2ce846d071211240868170812b003c0b7811504ee16742cc8893205a3f2c2258d730e4a194404a8c87100502560b78115001e0c7404a886a82e30c0c37f8cc51a3105be2e381151136003c0b7817110262eec805887c82e3171c0b78115113616740b88389208e11220b8c2770b8e05bc10285c9001e166461b86471e6622e428b81151136078c2f8847b119a33ac1be8cc30da213b429b88c31c0a236a0b7c00f08de171c4614115801e41042e485c7022a05bc46f90330c8e003c7ce85c7102614cc13b850d0b6e3b9443e85d104620afc718416f82de04540078f9d05ae09dc2e385b70c8e3b940b8903110f6113c36288d9118211bc6b54171a042130c390871f0dc61b1c71e8ef3100105be08a800f04ee171c7ce880d1196233477b86471dca21da08ac00f1f3a171c2db8115119a04667b8880c822b045422785c70231) (ReplayFast.packedGroup 6 0x25ea17fc6931226258443382ff12f51a4e349814512c11a4e242847f1da625ec13e866f136609a434980751e8a2542349c4ff09e23c9c1db814712c119e63d2848b827a272217fc7df122609f40d6865f025e05244a889c90f4a3a1a0d6c9c7014a02a44928913035a258213ec27d10420a644de427d931609f401780430caa122c17f8913014e266c7dd896085ff00d44c5867904fa00bc021865501c616bc2d882ff1336028c4b08925008e01cc0968e5c8cf31a4c33c899a8d2713e4280822b0d26089404c8961020605aa349c693013e029c05189131c1a2492349c98b036e262c021802f0ca919e60818f1f0917122c14d89bc84fb06dc0dd899b04fa2732245c28f0cf22514079c0c501e50bfe342896085eb010c0dd8654857709f42f389cc84fb11fc2408935139d088e2ba823a841305144d941ad89fe13c45f8820a8223011c025822880f713c42cd81ad022225bc4dc807b0292184203dc7cf04fa01ec0d68111041226e44b7847f110a16c42cd888b057612ec4d78d190e4233ec77a81811a163c3a088c1ad04fa01ec3c1878509e2166c17b86130222222a104c1ad137206b403d827d09e2166c10488ff1115082613e847f00f622141158c851a3106b613e847f00f6221417a888b035a12ec10482f71a321c8467d8ef5030216fc24088870f9e16c42cd8223129a37544448833051205044ce42f5835a01ec13e820909761204443847f110a173c36f82fe844715c43aa4209835a09f403d878508fe22143e785b1090a166c28b828510660bd468341ad84fa120403d888708fe221425e827d00f611fc44289bf035a222c104822312fe061417fc3131065088e23f848510ce065418782ff064108263e789ad04fa01ec3c285b10b3626dc17a83291aa20a120d6c27d00f611fc44285150b7e06b417b8d190e4233ec77a848b0302082413e847f110a1f3c2d8859b12522f6c4194209868a09f427f84f1029e052c4ec8919077e0e7c43941ad84fa01ec3c18785136e044617e895310dd01ee088827d00f606b443387cf0b62166c4d789931e1e0a441448727129106b62408485039606b2088c6930c8101ee13e82090ee6088c191807b02220c3442947738d2632ea223c94102be247a17fc50109f212046018ce882231a4c3e7847f090a09840888901032a0bfa088c1110d260aec655863e857713e42788579088d044625d85c10221088e27c850104460aec4df4209841201ec3b9830d08fe207c3e78485032a0bfc3ff477384121a4c414847f103e16fc7ab88068d2701ec18987cf0d26269c03d827d1aa91d565f78f128d2709f478742bb890212140e781ac80f701ec4d887cf134a1a4c3aa82bb1a2a254a15dc27d0f9e0aec4d286930ee2254a15dc5b1134a12042cd82ba8eab09f419146938092012c4a1407b8f9e11fc03d86930032014c68f877301de24ba349c07b05eb0c143b882fb12a620f203dc59b0f9e16c4142847f090a01ec02a819080f716c4280820900f60bcc13e84810b361f3c1428c0309f20bec403886719d101ee13e84810b361f3c2d8828518060a1c0b884f90a0213c40688c5700f61a4c17a82d7026e1864191822910510bd63e785b102e2166c14380d118ae09f4240828518060bd2349c7cf0b6205c42cd828701a2315c13e8481050a300c17e82f580f609f427c85011d5e201c191822885770a141438c030e4e250a104c27d0902121410281b104120c844c48d4905760bec4d842bb8902121413e8205036208241908989033a1f3c4d382bb10ca0bd4189890685eb120413e8485040a06c41048321131211fc0ce88fd1dc63522104c2f50eaa219c104819d090211fc47e85b10a020bcc3e7830d10ca0bfe15d818512ed08262d885010eaa0bcc17b82f504561204242827d040a06c43e7847f13060aec188830d10ca218443481df0a6e082417f86928eab1204242827d040a06c4612820504fa12043aa819d0fda3aba17ac20504fa261c17a832712be2664727820712450bd613e82050a0216c419382f4930f1204242827d040a06c4612494392860a444c34d5190ce26826a4c897033a201a035c06900d60b2a4b1c96312ae12944b64d2787220d524e8c9d113b93096193898884eb09d435f48218902121461247cf90421f3a4e8c993094a27423e7cd270f9e018c602896c9a4f1f3c13e8d8f12d91fc6805887e8eab1e143f8819d0ea9345e0eb8f0c982f305c4b64c83844a0c9a4a9c5010b62320a3e7c48104fa076c23f8e0b09ad09f613e84f10b361f3c30988ff86ea18423e7c8211a2e349c23f88ff0ade09f424285170a0216c43e7860f12a6050c09b895d05e634f617d889c92a716c42cd828b183624bc42947cf84fa11fc242851709063a3c72d8d1709fe13c42cd8619181e0edc60d892b025e05046038d3d12fa267c4e989ab12a624ec0de80ab04ce1f3c0cf4d3d88ee24544e3839f1175349e4d0822d04fa11fc24088dd102a173c7c7889d05f626dc46b86df0626214a68bc82104fa23fc4338d170ae225fc693847f11ae06144294d2792fe16c4278859b181e0c4c4db828b03f6053448c4d17904211fc278827d09023fac46b88dd10a6173c36f4cc983b62daa4e0c1d90be1208e48981f91365208641184811041208e23f88d68feb064460b47df83f626ca3d2c913073a271a345c95903ea))) (q (ReplayFast.packedGroup 6 0x1bac31fc16f0e7d17fe3798c3f0bfd163e5fd8bc92075128601c803b0a521282273cce10c450c2e298855485a31184273818684d7010480e416f85a216e42c7863f0ef2402c3c5816f0eba2f8c1858185057a091c135463f8f06163e2c782d10b72016c02c805d00be359438c8bc90c7e1d546f2463f8b1e0b442dc8d650e4a194438f86c70612173431f8dbb007200ec3be877f0a4212741f284bb0f9e17a231fc05d00b60b4c2c782d10b72359438c8bc90bf6186c02c854f0a6208cc76b863f0486187c5a5877502de1f3a2f2c5cd0bc90b4616887c48eb70c3430342d185a21e7c3ad869905a21e7c02e805b0eb6098416a818500721da41618305163d1da6188878a88ab14ac01a803b08a91d6e02d8059006e00d43b486070eb6116c0b5815c8ed316ec2c785cd00b6016402e805f0f6a1d6c187878720161ddc3aa824f0c4205c439682b90d8e17a46a387688f6b14ac01a803b08b6207a3cfc7850f6911561c18455077d1da625d8c1d0f3d0b463e287690f0a016c01a8039007601743da877920161e2c0b7875d05a20af4182818513da2c8458f8b27073e183c59247838b76163c2e6805d00b6016402f87550fbe188439686c70bd2351c25d87ba8ed31e143da8f8f0f061e2c34c875c8ecb1d94261876882df09440b748299bce095c64581a70bc22f1a411c2bf0655208629084a0903f0dfc1df480782c6057c53a47739436058450446078ee63bb2125c24b05fa16e430347ed958209a456e47cf857e0b0c3ab47cd82523d6a3d7ca99142a29c22c7c7cd0f9e163c00980110f5e11b409447af80b6004c0088bbb025203dc3d482e78bb60b9a2c7c7cf0b1e1e2c02d854b00b21ea464a87af022e05ac54f458f8f9e163a3cac78f0f0a1e523ddcc1d0f75163e02d801300ba163c18e862f0ef20b4c07b82bf00b601640b58a488b1f1e2c02e805f0fda1de43ef858f0c7a1e143df87b509b616ec261850d183a1eec2e7852f046638c22c7c78b0fda1de42c787df85720b0c403875c8b1f1e2c3e282fd00b6017440f82d5001e093c2dc82fd007200ec0f08d650e3e1c643638bfb05b6163c77e85e90f7612ec25e87de903f2dcc18a8807849e05c23f6c05b00ba0a3c15f82d30fda406c3e247ed80ba017c31e87850f7e1ed426d84c316fd1f3e3e787cc8fbf127c3da47cf9cde1ea23d2c5e3001e093c1a347558eaa01b422f8bbb08ca1f323c2c5c520251e0e1898773801e093c7e7475588be2eec023804d08ca2ff41c484630fc10db602580490b66169415b42298096011c28384fb04510d461b683508d171a2c4aa4447888e252a378c10502d519e61bb8678838306cc0e281c10de1082623f84810411064e23f8485036606f40c9897c8e1337bc74346f188fe12140c8897485ff02c417f46df808a010c4c644d586fa1bc21dac4ff09f20f821acc62f06450d562ba864681c7120442e84bd0986218a018c03109aa038a018c35901c611fc241891f1d1e2f4c4b28355121202a41da86df12aa08544ab804312da0704018847f0906195432f87091296349c743470981620bfc4af43b586aa1b7c2154355890611fc1aa8965076a11dc4b346df92da1b7c2f3895a8dbf11fc24287088d7f076c610469389f211fc278848109a227042be435981c62f4c071809309f213fc1ac83e08cf311fc240857319b50a7e14f882089ab411451f448b8a2a16fc63c435988fe1eda15dc101120509f62d185af035b0124026841e81cf13fc278859b0359038e071893701ce09f465a812b12c109f6071893701ce272427f84f10b3625840d6c13f02820efc0d642098ade13420d6c61919d5039e071893702862582071c0e3041226a40e181bf1336219c4bd40e384fa038c4a280c506b2039c0d682ba86b308244d4847f090a098434942bb808200bc6c240e384fa271c10489a9005e012426a867305761afc492803f0caa197c071897b04ce3994073895101860d644898e9903f61e9424589b286b31214241803506b1038e13e89c7057600bc10486bf124a00fc32a865f09aa19cc02480e30b621214241859b00721b7c130828701ce030c063802b12a201d448986791d311afe26a8673009211fc24286bf12f600e44998951018e039c13081948d7f135433986bf1336012410489a91cca25444998035197d1afe02482091352219c4bd82671cca039c4a880c31266016c75f88f701ed0aee10489a901560aec4cd44d584fa06b426a42158396085463644d5805e09f44e38c2d007e249402289c507b211d44e5427d841226a4071802f0b62166c13e84d512a2031c35f82610512039c433867313361d54492803f014630b23aac20901c616c42cd86bf051211fc24280b312c205ac03381908d7f258410489a905761b7c4bd899b197e266c10489a9028a1afa36fc47f090a065235fc32913651a4e133819512f5135626a89130d7e25ec34987de8d7f11fc2428195041216c4071859b0d260a1a26ac12d12c109f623f84810366071c0e189cd133615cc1bb84d48413258413e899b041204bc09688228d2704bc4b042ff842e352a13ec27d05fd0826104891305fe1a4c4cd827d83ae02fc1218575139d08264a889610412031c13e866f01ce098413486bf12f50bfe4b082ff133613fc2788693122604b4603814713920edc65a8cea8d2711fc24281f70e12) (q (ReplayFast.packedGroup 6 0x1e5e0088d288f2b00446984791802234aa3c7c01118c11e2e0088c7a8f13004462b478780222efa3c2c011182500ae008802a80db0044036478393f207dc596477f8a7a3daa3bec5f51fb11de62d785a50b56167407e45bf821216fa3bbc251169d1dd60828cce8ee3118481442958ba20a5239bc5050e6d049604081248edb17e46584765890a1f2a2f2c5bb0bc91d760078c0a8eb7031c72f40858716021202ec00f00b91d661848b148eaf0c5c41442e788d60b9a3aac4031fed1b4623686d08ea3003c7c5474b801e362a3a4c00f1aed1d1e0078e1a850b003c142428b801e0a2a143c00f050d172e00785ca8e8711ac581473f801e37a239ec00f1a991ce61868fb88e6f13dc6a9469d8b7a1a72347c5bb0d1d032e2f780ca8e1f003c5ed46f5801e30222e4c5c10e1d140e2908ec089d716f47c0449b8b92126a045c5bb1de5004e27f8502800b0e6c004866101160014005801289c319345ef82491b5e138416d42e1861e3a9211ec7ab047a2f9c3d9423d847a0b84226879885c308f43e88047009a0f7c22f86f509d60df4170878c8deb011c02686a50dea1b9462646f580a601440b586f38c822c3a2d0ca9102be290a170c11705c2330a275c789022e3ef417084eb0b4114b62ef8f54847b1bcc026804706fe0f842a2852d0c1224743e883df08be1f0411e872f0c4508f611e87bc894b0c44247423d8e821b8c34b8051009a015411e8513045e1bd45af84a50aa91bce5f386f30e6b1ecc22787c88de7011c02686a500921bcc48e86448e2f014400b80908dcb013402486e48de71844372c5990b3a107a352c4ef09ea0f82344c527181d192e029805102d518fe23b8b08824b00440f581248c67326c68d81d907e214fc1bf83dd1d5a0dc42f845eb9936346c0ec83f10a4a0dfc32e83b7016e0d140188f990471170e1ed83d70a110a2600782888b7f1a540b545ad801e0a6c16645a18b1a165438b86208a17132c68744a180223a0a24fc48910950d2e19b834a88ab00b4050864a87cb0f0c2b0439780222ffc2b984d2870b11945f48ff0857b00442d68cd51925091617d8e15058632920b8c247057a170a0b7c00f04aa0a2a042c1e90136021202ec30f17e900e617280d7056d00d6008804919e1005601183851ff61cd41df401380660e6c6ac401182de0e5c00880390e8d004601a85bf02de0e5c008873900ba00540d486330e7a004c61c870d1d95004601a863302de0e5c39e82fd0022093c0b882b900721d1c01dcfa11a3100e601a863302de0e5c39e82fd002200e401d83e50a16148422a81e104890e5e1cb822d006a0c243198011093e1e3c65482b902e2093c15f8774893f077c116803506121474122ce7100221c643928bfb0ca20b6c1958245057205c21cbc63f007200ec008800f093e12ec1f285210942077c11680350612147431985eb0f221e1c29986f318a61be42c2864d0d1216841cb86048c7f00e401d801107ca148411680350612147431f86a51eae18043bf8725049e194451e81708d4b16e401a463f807200ec008800f093e12ec1168035061214cc3798c530df2162480846338eb60042303c507077501665198207166d004602c816f0e6e00443b6805f8b723dc202dc5dd063233f202cc03502de1cfc2e08f70806b00443e240138c7e05bc3a884bb097a3ce43a4401182de34140b780110e96181c0098035007200de5aa89f303f62c72008c013006a181c35287850be605bc02d8059006e004400a805d00be148c29e857d0eaa32745b584d71ad60f1428481ef05d205ac0a9460780260174352805f0f0a18f426d816f00b20904303874b0c66016c16a8f210ec918ce01a8039163627c40fd8b5280270c4c009445582de1d2a009c31108aa1d5c00986e508b218ca372c05f0f0a017426b805b05aa17ec3ca8759112e0b0c3bb46338026116c3ab86a50dca177417b8ce50e8630da009c757002a01740b7845503561b9418882f70f161dc40098ce50d49004e35285dd00ba016c16a80130c6618442cf8bd68c671a942ee84ef0a5618cc3a1c74308be1d723b8c6a51fba1ea23abc60f0eae2f9c3d4475780b2183c188805b002600440b587cc88ab0c44352816f00b6016400980110a861d5c31e860f013a05ac3e686a500b2017c22a846d07120fec1f147578d4a339435286e50bba0c4417b8fa50eae1a946b5845f0ee21d743a147718d4a1e1401a803b00be14ac6f5837f1aba0f241dd475780b601640b5805d05aa1d5c3ac475d80b601640b5805d00b60b543ae879b03c60df43b8859514ed1dc680786ad8d5a1d8e1be844d19851d0e0b787428ebb1d8c3abc2c315cd1b9618886a50f0a05bc00a805d00be06a437285d91e72136c18f86e88dcb0c4402e805b05aa0bdc35287850bf6017c26b875d0a4618f429e857904561f3c3bc87570f2a1d643ba8897097a1b923abc7cf0ee23aa43ab477980be1e1402e84d702de1d1c3a48777897a2e3a3b8ce1d1a211d760b783110f161cfc3ae8ecf0f7d1da612b82b68b87170c6e546a58c7e1e143f286a50eee06143b446a58c7e1e143f2816f0ea20c4c18887710d4a1e5a3bbc63f02de1d441168d0500722c5c18287698c0e1dc23aac5230a7a15e2379c03900763e0c24f850b1df51ae60078bf48c7f1bcc31f82f70c0e1d7231fc63f0b9a3ed411686b88de7) (ReplayFast.packedGroup 6 0x2bcc58183f105f6228c229888e9587157c5614b0388ee2c2a580c4731625239e47488e708e22c32561c56911eb02e403b48e7958623d4473864308e22c4a47ac641160217ac67548e791ce23d2580cb0111360bec5814b1588ee2bb2581c64115e52c063798ac3889e22f248ac55f15851b8627a84fb0af9181629f83f10c0a346a1cfc2bf0dc10e66018839f07322452349c4f909e21a4c2bb4ac38ad21422560c0b90ce92afe29f83e6956f16f4428478b88b22192302ceab07c1180e023804d07bd06960d2802a846f1e2c1f14235846a08dc03644df8c0a137c3014aa78bda174c6a78cb6953f0e9c2be4a998a4a3eda244c48902d92a361de83811d6128ee3228cf48433083c10c8508904b209422e4a2b94762a340af8ab6941b28345154997931a276c046c86519d500160548004802b023400a4887910e2f92499c51112650e4e2ee8996870f0e1c1c9474387023f8a08ac53f022919f63a1867c8eab0e1c3aa473f84a61cfa549c5331e751f3618687cc833f00bc0cf47df8bee1f7a4c6c59b1319030609c80c08e1302a43844a7f8a0e05fc3c54a4595262afc0af8a4486a339e41a88bfc9383270457242af9892314418541779cae05dc1574a7795b202ac5844a6b9dba0c9a534c1d114cf0a0c0cb4a6393d60e7c5804a6194f22c4c0b28a1e94bf262403f4a59814e02a45b344178686105a527c1e503dd293603182ca8fbb166c2d885af0f291e8e3d1844d0fb916862d08abc93db27b456d47c387ae1f0a009c2ab00260f8a525c54f0c8d290e130831480eb01d404841ef863e07bc12c8f168c0f13dc3034a3f886a11720bdc4b91ab605ec60643b789e213fc1db495789e213fc1df4283850e255c14140e18b6216bc07049e58f8a0a1a13dce7d04f604a24efc78b07c12106422844f1081265e18c8df492eb3e142ab47ed8fda292c5268263149d0996132897514c2099c594426592ea09941318a5891f712fc26188fa92eb2c8c52f826916e924362938e5280130e7c004478980860104534466793be02ac05389e4804f008c0134659921a265c0fd8974804b07bc012812881c303843c440098012199c005c0330cb219841cf8e7b00163562333c66119a1115622a8667012d1fb63f6826504ce2b0a519c0af19c528562d28e74941b2a9c0af8a7e81d300bc07442f585ea2cd2504c27b0121280660c8ebb063d277e4ef80a915a927fe54f89fd943e057c53c481f83a2075c144455b941e29ac0b28ad88ab3156c26e85588183207c1fd4099813203024f8ca8713df2ac40af8a3493db2bcc4e7c32915cd2736059869e9397087c18f46658a4a2f0219bc3370cc927263178640938f13c427f83ba938b0a9c07b49c186522bc224bc49706ad06de4df89c1038a06dc59c49c1937e2cc40dd8b48937f06e40e381c3166526f659d81b7169519d65f68090869719d41a549b7839606a23e7c2570f9d26ce2ef841e900f11845fc8ccc8f070df453b47738f06201c3b94783941a299c0b28a9c873b1e0c1ce8a01073227f21cec39b073a2eaa4d8ca2f1556057c5404783975227fc1cf8bae806f00dc4f787828727152423783928d3f0dcc1fd42db8606078428e869f05b526be08b8c8f17f636545e749a9801e12042f08e188943042405e84a0857b16c415e49a79b4e31fa2c8c5ef07d60df42ab86f918d2164416749a588ba102c1a0814d067a0eea4cec493183d266e1e08e4880733a946f38257063a177415782b70072266608180f8920f003c6c141cf9c1e073c483498d89e21842156c04900960ab2474c46508c623a24c5c269093d044627b84ef02210a4e2ea8292931308741e38508930f0df42fec44d0859137e26f85870bfa10a24bdc53f0555258643986d3030d256e2e6902292af094c0c8495388021df24a8c5b9208525366528dec9293003c1878ca0928b092417c82da871f0e341c7494382622b6a117c10d045d1b062dd86c10d8e12342f4894183020ae4142493794c6099c595442f8a220fac2ad422f8a2617bc0ef8533045e155c37c8c69085e0b3a499c53103c208cc17d861f0d0e164c37b8f2e925301a46c64913983e244c60149258d4a15f2491c4631a71239e23088e69227131c24c490791120a1412981a8920b031472f490181523a1a370cd130dc113861798cf90b62097c42e43018602138207cce8501f11996745839b0cc9218e091886291ff21cc2308d6091ef118443986210c461b4c6f14889849e0a12443c13b17cd22160e8828490e711843988de485bb165416e468783c214c411986871e0d10661a88e6b083116ae69280ad0cb9143e17e850e899707247a5407780ee02420d0c1a109963ec22aec37707f50e2e2f085451eaa2eb41b48dd7034a073c43985ab0f3e0e2c6b783e706ee02cc03e807f0aba14a474a487386d2178420c44ad895a300a287c50f0c0a3d4c392486f8bde3fba304cfff0c110046008895290cb0044482467d802219f21c7c011071d096e008825a90c7004477f48618022360238ec0110e3921760088c80907b0044659483380223192414c0111de11f960088fc28fbf00447a047cf80223da23e6c0111ef9110e00884428f97004463341278022049a3e2c0111d691efe0088ca2882f004420b47bb80222ffa3dac0111c8d162e008858a8f5300446da479f802234b23cdc0111a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x26542d8828909f213c4071421588fe120449a896e836b04f40a88033029e08542d481b5132a075c27c850109e215dc7808692836b0854433847f090224d40da442b921e184a14fc98b115500ce0198143053e22ac019829f029a262a1bac9c912bd0a7e0a78032844f183c4b740ab8b6211fc242891b032900ce2d8847f090a00cc0558147044e0a1c0ca892f04ea19640fb8329053700c423f89ad093e25da13ac47f09023a6c82284d6844f16c43ca85bf0fba0a2a055c033115602ac0198795044e0f242d887dd0516116c16686951a6e0fec1e882750276255213ac031068a140423f8481090a0a6c66e8f1511a1089e01985b1015609d43ca87dd0516116c27884f90af61f742d185010b62120424282cd0d2a10ac3228a4704160244113801f13320ada055c033115602ac019829f02761f744aa429f815600cc13a81530b4613e427889c90c82191c2bd83b106e902ae13a80330b62082405588ad0afa0a1c520829f0d5d15f6019879486eb3f2c22e427589f213c44c184f109f211fc24084d10afa2dac031806702d625ba019c3751356253c1e481510292242409e860f006200cc23f89c9132211741c882751326307c0db86df0caa197c488427584ea10aa4c9c5b11325253e30784f909e215ec323491192223a1c4a749ab86ea183c1048995932220924c9c2890a0216c44e48cfe9323168c4e48fcb0c81260e2bc8982931739644aa49838f463eba3cac5b108fe121428b875f8516306a2d4c1d70b4616bc2d885a90b362f34472879481c715dc07146af8b620a24357875e8f4711fc2408e630f45246e3ee82868d273c9411d80650d251e8e23f8481206906d601889d7123606d4002479d8f46113c229879c930309f43d5497d936a26ac194899e92f300c42d8847f090a3b4c09f86f512fa262c49d41bb92f2071c0dd898292f326b40dc899083f726e448d81fb130125664da899f03ea25f2485c1f503f2242a3afc92d12961d7c0cf490f83ae15d478641f7921e07dc4bc48d1982e258c468490992b2029c48448ad947e04ec4e3482580620d1427f84f110491f76018834509e212140e98db281572594055895886bf0c241af44478416111a0dac981036a264a14fc995115a06f44bb429b8536111a10ac5a30b52012c10a829f0fb92096307882492ab25544ae81fb1211265645689948c1315343044b8f80ae01441fd4b838a4638ea2f8c05700aa17c25bfc5e30c7e103c6114b758bba308a370c6e1200d2d861eb853f07a23aac2be4a9f8a4a2a7c2844b1789ee05e40d449bd962e26f220fc3d9083d2d7e2ef8470856f0adc1584b539fea3f5a5a7c5e7176d2d265cd8477173118e62bf86390af9263e709898e927f37ac1bf8beb0c0906c62f182b281c73ebc49f80e2835306c40d44b1989ee342252dc53f0d7615f2285ca5b1682099c58c41b18a1606c259dc4af1a752ce62d9841e95db2bb4578445585862ce2132c26508ea11521c5c48107152bb623a8aec96730afc416482f857e20ba59bcb8908ea2e0a599c5cd058609247198c5a855b015402982d5055925d61f5897508f117b62f6853903be31aa2ffc5cd0b7217fa55fc047009a2afa34ec2c30d392cae7da8c3118792ca6014836a834b17847af807906ca0692592d00b10ed2a9e23e8aa68aaf38942ab808706f24052549c24f05111326118851115250d862648360822b37ac5f58114856f3c5415b41cb83963c32591c51d0c010d861b08f5e964319343ac4b1f83ce08e249bc3a71229115649b8b78807f00fc22a48439086401a56bcad708e62b62389c7130a4608ea58dc02f1b0a1d6a58bc1b903862cd2521c02d185a19cc5218f4481fb003c31f80fc938f00c41a289c6949b24a46fb406b80d624a452683fa810316c4433828a804b020401240278e96009c4f24b1582ea3b4a577c3731ad9280e1b98f1893832dbc50181f9173913ee27a84fb0af5239e05e8c048c2f148c30b48a3974211dc5d1488f849e0a1a41bc2190649157605f85730ab91f2e27b84fd0af51ede589847516151c2e3e582868de716e476f464995ae11dc56a463f801e386212cc259056501d605c80748b5b30a45b0441786e60dbc1a143e189ee08921c1c5cd0e1617a2138c5bb0bd1023e047859b09e218641c18031068a1994047859b09e218641388ceb0de50e0e321896e84e32194047c3e10706223c04783e10a46185c65089070be616742cc88e908e20fe42af85750ade2b645888af9138207142d682cd0d2a29d4752807f0ee6286c08d80a304e209ac52a43f98c7e228a1f0c861011d047658a8aee811f023c08e838388e2191458041e587f22bba08ec88f011e079429584f709de17cc65086450b3a003c581811d0c9107963228616823b24a4090811d01de2b040ae408f911e3284007808f08e223a420b408f918a223c24785f303ca0e0c29f83f10cba1994759808f0f6e0f8439b821d087b2bdc23b8af483cb223c650800f08ca079420bc83715e1079644785f3091e148c650859d0c92003c21e853f0a1220dc5778ae9162a0c9410783c903ca389c20b4837860a0bec41b488f91ce2184447864315e62c3618482fb11352c0e5818b0e96032c045874b078c8227fa447c88f0de5228e5868475160d223e4738861111d18fe239863e87f311cc57843f787f20fdc036488f8c82) (q (ReplayFast.packedGroup 6 0x59e23381668f872a6c57b82e904f502de05b8e388b03148c2c0443b944a0a4450543e78a9219ec21d902c83fb14745918ed103f90e8629e8dc0868b0e441a28e8d07420de41eec3e7139a0f723d2c2cd16e51e8e5448ae916ea057c6628a368f2b2f7c1404791829e0a2216ecbfb022e0b744d7478b86221df63228c00834b3d7c02681a485e329ac178477586263e6a3b6c13318911d7e2e08dbf1ac91d2617d8f3486030c043598bd88e8f14c40f089271e691c4e1468bcb1e691c1e39286510e421a340fe894106550eb61848d65046632121d2c3ad074a083237ac00f1dd51b7e7948ed31e3e0a12357c4d70aed1aa61fe8f4c8d270da46b78c7307be13d4030807e8d173c2409e8dde8d0f0c343a5467988ce3ef408b837d0b1a358a33ac5d11b9d199659288928cb308cc40e463f911a181680588708be32c7c14f4005800a2d822e1c00516fd16d60028a9e8b63001449f45af800a263a2d4c0051eed168e00289368b37001438942a3800a0a8a2c8c005106d03f600280fc8afb00143024561800a23d228bc00512291426002863e8a0300145614219800a086227fc005158113e60028e8089e3001452f44e1800a1f0a268c0050ce913060028a00893f00144c4448b800a266a242c00512a501de002807687cb00141f24483800a170a240c0050ed911fe002903c889300143be4447800a1e92215c0051d55096e002825a868f00141a343c1800a3e4a1dfc00510b90ede002883c876b00147cc4399800a3ae21c6c0051f510dd60028eb286b300143a440dd800a03721abc0051ced09be002826e852f001414b429f800a158214dc005078109f60028dda84f300145474275800a1d1a11bc0051c0101fe002807e81a700140694227800a30aa10ac005182908360028508841300142da41fb918e122c46441f7800a39120e0c52107fd06f627b84fd0aed06ee2a48236836b01a41ab4023804600a41c687868353173c16284c10bd106560838279195d0536161882e81d726dc0d440e78a722caa070c84307bd02ae1068b16811b0bec34340818b722ada03dc3a5140500ce00787cc806314442c8401181aa2692004c5f909c100164c08005011a0044018834509fe11fc278848500f600cc04080ab01c226346078c070aea06541df81b512fe268448c80a7037a0022070c081000a00444328031068a199467540ab802200140188345076e06d4055408180220234018834509fe13c43d180ab0102301c1df8a4c8103191c04040ab80f600cc002847713a9020603d8033010101ee0088865000a0234018834501cd00ce240847f09a20044002808d00620d1427f84f10b3600cc30c898d181e0c446038fd705ee08241df839900f620fc599888c806700140088865011a00c41a285b108fe121467583b712ae145c66481450dea24bc428844f109100160fb808d000a050409f87750022053472c897c800b004400289d9006224ec07080eb0156245c1cd89d3006615d44cf81c1014e09ac4a38193011902ae00889d9011a05140dd80ab12b1064e0808df6800b12ec008803108fe13c424081fb122e00cc104893513a6267c1cd80051166064c0de8c0f19e622e20fdc08d028a00cc240847f126a00444be8ce7180a02320fbc01100620d1433280e083770234008814512f226d2046c031068a11fc2408485011a0154025804d0be2258c4b687f50fc506d6008847f090203ac2268865037505360088cc6811b00c41a28011011a053433287a2811b120423f814d036a03ac226808d0377231c25e88c8811b06d43c58011011906d60088966829b25b40088031068a11fc24084d10cca00440a68209132d0536008892a81d711fc2408c9e81c722cc24588b481c3120423f84d100221e8c4ec40818f462772019c9db002300cc32580108067004402a848508fe00cc0c8805300a2015c040860f08b628244aa4033802202041ba80328103004413e85f1009a012c24089d10fa900ce2f8804d0096168c2d784810846258c3ea4011802200cc0a6814f0286038a019c01102860044019814f053d00ce0a68011802200cc0a380e0806700440198147010202ac32c890b03ed020613a801080670524008c081002200cc071c86712a900ce27f80330b5e3f24040896f01d62092008c08108fe1214769815101c624bc01985b1002206d41458031068a257460b82fb1071038e2d8859b0b5e00cc2d1813b0892054404081bb0762038c22e41bb806625a20dac67912d102060da808101561a2c0dac4ff006616bc7e4808112de183c3238a9908b9020623f84850a2e020445585b10ebd02064b78209006613fc2d78fc9104900ce0198081036a05240a380eb10ce07ea0dac033010225bc075c57506aa116c66040e389e2166c21540818102051c0a1803301c304c405d8d0102d603840428f28810300cc0da88670b62038c040828509e2166c309801101d630bc354835912bd03ae01981b510ce038c040848108fe13c42cd8613126a116422d8011090a257c317870701d6054c17f832308e20ed420a86a881d706ec09d820b124224bc2d88285053624b44ae894b123e2c6c0528964810300cc242848303ae02040a68137020e32bc075802b0f2202c404282388103038c0da803310ce116c0408f6712aa04ec22341b586ea25ba071c227006606d40a78867042a) (ReplayFast.packedGroup 6 0x24941bc8389033606b446d846f199e011c017804d009222bc3e987d50b7227d4585870d14f22c140528ecb035200020d6c91d00a6011c02487a70fc216e42288ccf0dda1c6464789fd0859066e023804d01c2180c352805500ae06b40cd87d111b6135a0d6c1ad0fed09ce01e891d008e0134803838904e637943e4879918961eca139c047009a038429f86a50096015402b819b09ae1a9c25c85990c260c44378419b9fd6006c00e8d570b8a116c78d4183996e1f5201ec1830bf600f432040cb84ae347201ec603007a014c028816b008e18bc02487af086a10f201ec1830bf6191c301862f11b6117c0298051009a012c01e8047009211bc48e900702d61e741bc82290fa622bc3a287d50b7234e423e875b15ee1ebc5388acd14a20fb4065819b0cb508f615f8f728307180c0c18641035b11bc3eb41838c060db4291863d030606b411e82ad0c92303a11ec63d047a1bc20d6c63d00a608f42f9845f008e012402a86e5035a09cc16982d919420b441438143026e1eba16cc3130ec209143c6423d80a20134188823d0dca328413982ed1b721cda139c04d0092169c59c423d88e211646be41838c060db431e845f00a6012c024805503060c4413982d505a2095c0d8823c85a3015c026804b003a1f443b084550b9a188439686c70f56408c37284bb1ae212dc1a787bd1a82351c3dc42738622148c029804b0036007402a8057001e1b9c6078251069e112c22c827305a61bd414381371a8a3b9c6d981e71eca12ec3e887bd0ef6269c3a04273801e0144026831708e208dc39b83fd1a8a04343e888ff0f65060e301836d0c7a148c00c801d00ae183c3c886e7181e0d3c22c827308160b440c183210d4e13520c1c04d0096006c023805503061822168c5f30646003c14b888884e7148c607845908961b9c00780530be6117c00e80550f8a09cc24d852d05a60a5c35383fd0fa21ee43cc87bd0f1a1ecc2dd837d05a214d455382d9100d14b602680491c0e2ce430f427380960064024868304e606c419085410a5a13563e887990f7a1e3426a87b28f8b148c60784590dce014c028804d0096005c023805500ae05ac192827b0c123c9c0a9479186da014c31e804d0096012402a82d506461e440d885e316711e461b6863d0c0608f611e864988b211c2307c63d0c1d0db630186490c8a1f04317879907d61d6a0d6c017003a0db40d6464988b61f0402a8051048608cc029805102d619223b5c10d11fd1d6e029805102d62bd237bcb210e551bc63c6900b0ef5183e307823c8d8708cc3b546ab98ea11c2353c04d009614ec7494677808e01243d789ff13921dca338c23b104e000a337c4c71e7105ee2ec817a8cdb08b440c466b81720242334c47508ee2da21eecbeb07b9198e25e8d4705721c3a330c00f0f8a082232fc047009a180c4fb8b8e8c3f1e4414245af88ca380a257c511095d166e2328b128aaf119435344af8a6608c44ba44978622191a21dc44f022e118c1cfc6ab05ba1c645e2408d8a62144c11981e10c3e0bec04686f70aad0e2e556816115050da605780bb07ea14fc03180650c720da4492434b88ca0e7a12dc251061e1b2a0d6c5e3035a096a136c5bd060a09b217ac3eb07090b060ab815b056b02d40b5429b860a40aa148c2170b3509a62f98523077d099e6c38dfd0bb60a6a0a0cc8b071500be50f802f146a014460240f39a6a000a072c54f204901be1a580e4805f012c0248a0b087601bc079802f140d03ce50f8053028228e41948ccf000501be00d805504c201bc0c78a2281b70ca400140cf80a2015c1fd823c80df01241338263140e28e40a0813513fd00be6fd80f2800701bc56d8003005e26c4064c0af0de1000e56d802f00de26c45408aab16b633145a58a5d019227cc0a280ad16aa087c4828b350cda0a4433b80028193297456d802f150201bc555816116de26c4064814916da24e433983d10cc63a245b340c994ba2b6c017806f13622a046628b4b16aa241433686730cee032456d802f150201bc0018aaa81932b6c017806f13622a045558b5b198a2d2c0b08b6f051e0a4459a821f07a2383c52c82b5163901be56d802f150201bc5b78165145e209452e80c516b633145a58e4f043e2cd414880e5019219b2037c94316da01bc23b8b6680df2b6c09689f3025e2d540958a5d00de00bc540804107a2239c5178b4b0142241432d866d0582032633b80f280df01bc56d409786e22cec2578b2880df00bc54080c9018a20bc555404392621b0a017c1011466001c5178b5b19c63a6c6fb80b5179a2d9c4f9802f155604c466c8b6d054e26f43ad402f820228cc5ad8ce300ca37dc5b3804314ba268c74d8bcd169628bc05a89f300de027c01780c702c62dbc06d80cf012e081413486611d3a24047458b6d07222d740a48b55006e397c1a484970cde2dc42d782f484d3010c52e86711271033e0218a5d16b6338c05a89f3020237dc5b38a33145e19ac33486710cbe09a474e8b5502922db2021c0cf16b61c9c09f8143054e27cc5b68b35137a010c41b475b814200b43ad4837805a04046718df7013e02bc5b38a2f0eb733b474e40cf819e3a7c5ad42699e8a1d6c1348b4b1cc22c72417c12b14b920960b0812b155520760508a1a8feb148c1da47e38a461f7631e8fea8d47067411681df0d451f36424875f10ed))) (q (ReplayFast.packedGroup 6 0x371c041833b0236033a156cfeb0b7a2122139c8770baa1474184827304f716e47d642738a6214d446588c91f7e151c3794269919a1194134858f0e322f743958bdf05b509a617e88cc848f08ec001424395b2029c4f4424189fa13dc059807e847b0c446cc40018002198211cc00104d1008e0008022846b000438541bb800206ea114c0010941077600089de811f000404741cf800208d20d6c00118c5066e0008a7e831700044f241838002218a004c00100110496000812482ab000415e412980020e5a093c0010d7d0456000838e8223000443040ef80021c72075c001077d038600083b681bb00047fc40d3800220ca067c0011e39032e0008828818300043f240ab80021f7a036c0010f9d00ce000803280b30004221405780021efa02ac0010f75014e000858a809f0004027405180021ea2026c0010f3d012e000879a809300043c7404780021e1a017c001184100ae000802a804f0004036401b800214942fa800f003600bc317862706b21ed40238dc31b8a03741f8840b004e0cf4653404780020c343bb402f8a4a14f42fa83a1005e37240238b4500fe3492023c02f1b92011c0248d25015a0452024c02f1b9214f431d8359074217d477483750002094400781ed03d60b8c01580d3050d011e000802f04a2003c2fa879b06e900be00d86291b8a006c1f886290a4a00bc013c00103d607b47d38dc3061a04dc08d802702761ae4015860703a60d340c8402f8a0e0ef41fc812d1b85006e186800104a23e3468d801b1a0614f42ed800f0f5217d47948e29042a37840178f1f0972073c7c4403d8002076c6c786bf02b9006e00082511f1a14f46f08525003633e417980eb1e521b7c2838f1f0cde0a140e8823907ee394400685768037000400d8251001e149429e85f505d2049c1068381005e176460680dd081500be2fa853d0a4a0ba41068381073209447c68de1000214947948f1f050e0a1406881d1005608e41fb818b00ca1aba00dc53d1bc2322429285f506fe15f423f830d0bea0dd40f580ab19360dc468d85250036176431885b107aa04ec6d6401b84a2003c2fa8d330cde1b7a00ccad908ea2b5200bc53d0419000600b877b009200bc00b803d0032116c22c8001171e006c30d878d0f660c44230825b05a10066023802f002e186c00c82d70645006601e801900a60154077801b0f1a0c441604047803600f45f9878d008e01260178d0d19961ccc2328cd2808f005c3bd401d8a56023200bc01b00a600046fb804700921dcc000804d005e0fa422f8cb70e62193c00b844b08f1005e017804d007a006c02980011bee005c30d84710dca006402a80ef02aa1c5c48e8a3a802f00bc29a85f30002014c028804b0032005c024845900aa03bc0ab815505ee1c5c1d983a91d8635e422f83cf123a16cc2d28cb709a20acc39581dd05722f7c27386c3128a0072026c7bd009a012c2a28e92807b006c017861b008e01243258b0680370164225801b007a015402b401d803a1204119879280ab033c000403d8ec2006c3c6803d00b2112c2528d1f00a600046fb83110032015416a80ef0fd9015e02b878c807b016401e805782461cd201ec01b0f190076119822d0e99006e01780590896186c065801b007a1914295800100a2007402b8d5719ee0d4c060403d923a006e08680e105be332c39980cb05ae0164225800100a6012c0248055171e148c16a801b0c2216642cf82b30de1006e0178c77003601540c7861b000200f42b7876718861a643f440e180b2112c00080cb019f18543738c0f0ad22e3a065c02f021a155c17d82df0e8e332c3f9873318ee1fac353900b0f010166029805102d60164017861b009a032c21a812315ee0c8c1928bbd08be00bc00083e908f21b5c2348bc90305032e02c805300a2015402b827b01960154028804900a6011c02b87c30bf200bc30d8001079e0f14587820d0a2e033c2958642819700bc30d800100961aac22f83e9070a16bc36e853508f224743ed87710f41016608680470092192c50c80590092013420d802f00020fa43e98467094e32f202cc00108ae10e455f8b8e807b0134025856f096d00be3e8802f007a01640298051009a006400b80470092197c368862f025205ac3d7405980a601440b5863d009a006400b80470da204a433b402f8bea00f4000801b00aa032c02c8251061a00bc2fd80e10ad2157c2b786f51b660c34029805102d6000400e80571d2e0d3c1d289731ede056439a82e915ed00be02c802f01960004029805100aa015c0b5811107f6197c12086e70c5e34d4569411180a601440b588db0096015431e878102220b4c15f8ac880b300bc06588db0002014c025804700aa03842ba863d0596066c3f587810ede04443a78831048e2cc42de89850bae01641fe862f0c52108c3eb419b8196015402980e1059618f40178051009a011c0cd86d10f3a05ac0d68c870e7506b602380490479066e00083f101c30144000805707f6032c46d84970c8e35c42db80e0805f0c6c01740e18f7a1f0479e877a807b1f4467287aa800300f4000819b00a2015412180e083370144026804b008e01541218003045a18243a641118e9e1fac0ce87808197177418c80ca81c308cc001402f845204441c640018002011c026845f07bd0006139803d00a6013402380e10c0614fc48e90070976) (q (ReplayFast.packedGroup 6 0x30641f88b7007622d406088710ebe22e429185bd0c4a31dc25e872d1166171418283fe818300ec45a80e30586223463b8ea50e660bdc7bc403b916e030401d88bb01c6223408c88090eae00ec45d8871107e078e182834a823300ec45d85cd115e20fc7da872d0d8e3dd4811403b915e20fc01d80cb8c7a339201dc2c311720c1c7df803b1165030645b88af019622e429180c10fba22ea060c5df019622e4291800f01c622341288359061e241c1a383fd0182112c3b580ce8197046444680cb034f038c45d40cb8232223400788af0bbe140c45985fb034e16cc12a824f04a621c4125844b19d611ac06541a78bf611241a383fd019e33ac08b902108c6388208cc00f115e177c28188b30bf614ec2fc8251068e033c08c88bb19d6118c38d83e91cde11bc1d086928233177c0078251068e033c28a85cd08ce0c343108f750e79043e43988f70da61cac5ef811881c7038c0d388b481c7043c07184bd097e22cc0f188b6834f043c07184bb1bae22ba087c5cd0e5a3ed4087880881c7069c0f188b303f622e417e851501c6171c40441fb8d8e1734811883f034e078c45982d70c7e093c28c83130d81069e2e6876d116d043e16b863f0e5a31dc45a81a718ea22ba071c2d70c7e078c4598699107e093c2dd85cd03fa1b1c2f482b903fe22e4071810f0e1e07ec37d85f7088e03b427c41ff83c622cc2dd85cd0d8e17a415c82d70c7e1a6441f824f0be607fc45a89a9177a1bec20888ae83ff078c4598699107e0b5c31f8c770e562f7c45784470d9e033a0fec1e31166003c34c883e83c70b5c0f1872b03fa07fc45c41fd85ae0bf41008c77116a07ec28185b7001e20fc12485cd09c5078e5ef864d03c60b6c45c41e383c6385441f41e385ae07f445a8c7703c61caa0ffc1fd18ee22d20fecff303f7178431f41e397be31a42938c0f08b2112c06781199f7a16546ce4113860607840fe410f8e06033e04180cf1199020e0418313109207ec12288928107033c4668083021e233c08988cb0c7a185a089c0cf119a044c29588b1046607ec44981e105f6020c24788c71e6e1a3c2758dff10ee060442486b7147a2222089c083019e233424788c70c32003c2758848821f033c466808303f6224c08788cb12660074458410f8106033c466848f118e07ec44985230c321a640078848819f1d6439286510b7207ec44980cf048a2122067c1fb11263d5c43b88bd05fa17ec06788cf0bea3dc4196880d05720c742e18bba8107020c4678119101a07ec44988bd05f60914805884910ee09d45dd831d081e2ba43d181311565020e2258119101a07ec44981e30e5619344a888cd03fe2f7c3d687b10b5e116c458808307da0bec0f082df0a3e0b1414086550226043c2c9824d06f507fe0fd86650a6a232464588bc83c707ec3328de518ee232464585468233078c467853903f6224c2e68c470e66194408c41e383f6224c0f1844b03fe212400782fb045a387c43b824f04e22e0c46689510a3a1c1a138c5dd045a07ec44982fb0bea081422588cb0476143c0018b4d119a1834523862d16a20f04552816315a216a451441ff83f63e1c44941fb83f620340ff8271057a2124161829d1802165c463429d84e20a7415e884903f6203431e86eb119d0a7646581fb101a08c414e88cf057a212416185bd06621adc35a86c71e8622f446485db18b90a7630d82bd109209c4161829c857b0af443b82cb119e07ec406822d057e31fc42f8732859707ec40682bd10ee07fc00782711706077c32c88cb0dce22c415f8c4f119217642a184c90d6e0cc215ec251001e07fc15e85dd1d9a012c45e42bd83fe094400782bd05e601b445e42bd919e09c40fd880d045a07fc2e68fb50e661944156c00f194204dc19882b90d0d09c6466851d03f620340ef81ff045a0c243ac87250ca2208c43b82570e0e0cac161884884d3363c3a541ff83f62034188805f119907ee0ff8ea510ee0afc0fd88cd04d2233c13885c5094a35c4225808284e30afc4678ed50e5a1b1c2e888c704e2351c25d88c91bae22f214ec8cf11961e2c2f288c684e70c1442441ff85ee0c4418688cd1092170428e81ff0eae232463c88cf04d339bc45e41ff86222334186884905ee21dc3ac87250ca22fda0fdcea50f9a3a9443b85d1117a09447ce88cf04e6231c28a875906121c7c0fd8f750d81020e45885cd08ca0bd46f288cb0e5a1cc439985230d8e193c328853f08f20cc41f4822b0af612ec13885e90106231a067c8cd0b721734067880d03fe09a444941ff919a0c34752887706120d2a067cfd31199020e2e285230106131c26788c90b7a21247f5863d119e14d4067849b10420cf414e830f03fd0a762de88490b8a186414e81ff83fe224a14ec25100ba0d6414286f5026e0a7417740cf8106131c46485230b7a21247f5863d119e14d425d88b10302147c0ff8893120e112c0678877057e269c63e880d0e661fd4328837906620cb40f98fc48107148c15685c50932310c2de8849010623247b285030b4e17843328e0f061e30cc3fa821300f613ea041c5bd109218f44678c430302171424c8523116214d404181ff1126241c22580ce83ff16242c182fb1c45033e28f85850b060b8440684650c4216bc0ef85ed045a1cbc1ca81fe8107233c29a85bd109216242c188770cca0afc351880d0fea) (ReplayFast.packedGroup 6 0x11341f5803109ee149c6a2822f101d00c61c88463095e203c40585db00650056188809b0466153c11d80e10042093404180150b8a12946b881fd07d600c434582cd08aa118c5a340318a4e171411d862f0c563954785890d1e3635b419c81f702f60b3422a84d91686018c34f40158466153c11d884b101e0c14161853303be2cfc16680151e12117c018409b81c2026c041424d86221ca40d340e18042153c070878b11ae212c3758e6d101e3e3c43c40e1804203820f8c6e704a906ee373808a81c3153c04688d7117e17341198513055e12ec6eb8e62811b0c3c3be40218042121c2a7808d0c8a13ac11986710006214c269830f04a225241708df91e3e04dc534861e811b020c046809b81360c441be83eb089a3244791845f021a093204dc54b03fa14ac18881551f190236119854f0476023429981df0136005404283110b760b3422a8b3f060a20b42618e2e8137143423d85ef06fa1bbc802408d8466130c27587f9001e0c3c1288085089a0df4217880b0df2176c224805118d21aa2042c6e703f901ae22682f480bf0dfc2404021810616ec04684670986143423d85311fe21cbc67d86e310de12340f8830a803f16f42dd884a8003000400f889a80032244148863d11320a44160863d0722152c2ed85f51f9a033c5dd805f089a0df428883eb08f21b6c36c86c918d20e8c1a28429085a021c3aa886b07fa04340428021057e0004526806b15c9008643582bf161240245c2401f9b361c8c3278719191e1c7c35088910bf60b0422980e100be11e40dd83e90042007c04d41bb9776176c2fa847907d20e1c0dd8d3f019d06ee1fe8595083a00040788281052a0a82070c891057a17ec1608be7052217d45f2813d0722221c2ed863701c23f9429085691c821064158835f15d5026e04d81ba858311bc44842bd8bf6191c14842b188023f8400042a1858620aa14ec45907cd0a46672889085030b345728b8902920d7c5bc427d889e137a13dcc3f1bc9069e2a781a684e30a644444255885a0df404542538ab629b41948a6e849b194c216424b88c612ba124c3f3004d08f63aa802a84631a1447387048093095c13e82b302e60122113c44d011507fe127800f1cfe13e41508286806b076c01a41ef88e2105480341ad95c211d457241778bc6142200ac0150a9e1c440d340158116177422d86e70a9e005418e81ad1d3616fc8128177046616fc5ac847716ae37dc0828e850a16211a0d6c31d035a08cc56941ad863a153c21e81291e1a2bec60e81d11886398a00ac1ff08b6153c119823b002a2b4c3178ad6802b08ec2ee845b0dce14ac2f985bf002a0bdc305812f028a07bc1138f050c5616a4506848b0202103c3b28df7035907be317832f1d861ac40678463084e0b741618834802b177422d86e70a5617cc6b8848f0b3e005410082b10c5a07bc1bf820c840330bc08082c102d604b46fb8065151907fe22d86e70a9e14ac1888f8f063208f476682330476141c56985bf025a0e4c0c983bc834f08cc12340e38d6a17141ff408d8116153c30d86450a561b9c22d8fa31aae023441a84eb1129022e01d854f03fa022c404823104761914001408b84021cb436381a710e2038c0ff88b903fa00ec2a7808b0f1622ca071c1fd1176038c4464201807607f445d853118fa21c40d3c1a7040222320d3c1fd034d08060ff8f8f117107fe01d81ff107e0c1c0fe8805117507fe0fe88bb01c622342fd803b0a9e07fc438830d1d4a20241188643048d07fe0fe88bb00761bdc76b41fd810222ba060c749075a1acc2c48794810302044048e6f08de22345dd860481030804200803b0102030410085b3040a14cc118846f03fe024c0678463019e11bc2ed803b0a9e07f4124888d022e2a7462a8aa884930c4402842019d0a11bc01d8e3f116a313c438831904ea22347c3883e83ff00ec2a7859d0b6e003c2e28e3f107e22cc73188b505863b6c62c41fd88de07f411d8ad883fb2934098812f0d761862060cce5149600ea040cce5007608c4102854f0c8e3a1423785490bea030404089291bee16b456b8a0f0c1a046605984f08183030408c8fe5019e118c51686690c1a16a208cc47515b1030655c8ccf052211d450d408181022ae46678291142d020656a8b651fca017e23180ce807700ec08c80c1101222dc02f883f01021c547c3888c810318f445c80811ee1017e01d80c1101222dc0fe863d00bd07f60608809116e154c02fc05f1171046645b803b0182202443881190c7a22e42dc88d4823300ec67288ae807700ec06088091176046445a85370ba609ec45c41fb861a044208cc0c1101222ec08c86eb107d04660608809117600ec45a8c770e661944397869701c6223429b800f061e0944457822d1b5221c403682ad05e5037631e8710818322bc06088b701ba223407188bb0fc622e417e901b10e209d42238bbb07fa033c675845f135e1c646f840dd916e03047ce88bb007622d429a81e704a2173c06e85e310e20afc63e872d0e561b1c3268d47116614841da875906f222e4187894905e6112c086843908ca358c06740dd81823e7445d803b116a14d4128800f06b20d1c2028403019e333439686c703ce00ec45a88b7061a3514752811f10e2037415f8d471165030606088bb023239bc4464119818222ec45b883f05f2339431e83011171)))) (q (q (ReplayFast.packedGroup 6 0x3c945b1800d023608f2034c04903ce003c03683268093041c030806904a2003c2fc8c2705e606fc07f817b064e05542f182710092132c14f8fe9183d05ee128806900c203fc0bd81bf064e309a07fc25105e6309c53980ff0e9506fe128810700ce17e475286f502e603b42a08287020606e4112829f07ca0f1420d41b987a20f3420d41739d4a309c109817318063fa40c8410784a2061c083828b0212018403481550ad215bc2ba855f0bf20fc46eb8c030a02054c0dc82e903772b4c57481f913c506e62fc8c2706ae320a0cec5f901d607b4015418781da1d2a0bdc155036105e60e681c9050905a60eb888482cf07444724157817e38e20aac2c70592009a094c4cf0de903ee1668b8a81e713bc1f040f18a7e16d2073c137011d038e1c58b7881c314941dd40178bea005a06cc7c715f1032614b8326818f087c35e405d8a7a0172062c23b01e5030e73f890302a502d618a835f000d011e219804681430fc47ca407f8a7e01fa04dc5f70561024e119866c80df0f6c037408d888e1ce2043c5f504cd01c6282824080df02c4270405582a628fc0ae404f9702179c5d34045969e2e2a021c0f701f6101406c844880830f4c08c400b82f22cea003caf30082001c545800b147202840af804513f1002e020800b025a04c44fc8b9b01522e641e884731739002e0038a8b156a05845ce800b028e0f445a4400b808227e4054800a808301045a48af300aa28e40038a8b02be024a020c007151601bc5cb804f14ca2bcc05e80c50082196c0388b9500863a42037c055000e0f247cf405580de2e7423a8b99078e11cc5cd8af3000e2a2c1e683d3172e106c043835d06b63a442518335172a0eac1ee893d01c6148402a8ab4810f001c545804f14ca0314021407186e6021a037c3d117322bcc5a48131015e2ad40a389f900e201bc0278a65000e2a2c135808783660384084802680e302bc66f406f809e29945ca839b011901564dd8e4f07a6127c5c9404f95e604ac55a80071516057c51c80c915e501160968ab4800f001c579403f840e00fa003c1931732001c23a8b9c800f2bcc003804513f202a40c98b98808b2bcc0a3815680170f445cc400795e6002c4fc813f02ce2ad453280c702aa2dec0038b97008a196c0e181bf01c22d545968b9514d2121c037400782ce2ad40638af3016a05545bd810107b2001c32d81b3038e1e145cf400b82aa059c55a8af30202002c5cb84151d4239fc0618a6507922e64046839b172a026c070865a805b39fc0738726801705540168045009e30b43398167156a2bcc080893914ca050c005404f82ce2ad4038815516f62bcc08081c3038e03845aa8b9f01e201545cc400b97360114043800b16922e547ed80bd0252013c0ea803682cf2bcc098815783262d220aacaf317263a6c5e640f1866e2e52070cb7b037e038459640e782ee30ba071c3d102c22e72070cb7b0372071c59e899d173d026e022800707b22e5a049c131156902363848938810b0a8c18f408384f61d6202ecf8d0a4a0552019c3590a120c8a018c52900bd00862978e30803f191433840158d621d22004c00904a20c3c0078083002a148c5c186190896007c23180210062231411b85e307fa3d3c0284031861e003c5c184630a461864225825b021a07c2010c08300120054187800f1706007c23185230c32112c36a8c8f0d02194436b8479118a0fa4010825b10fe043415f833102d208ac049803103ce08b440a4031861e003c5c1825b0a4617cc61383270efe08941cc85810e0a01743a5873f095a013413740218012005400f830f001e2e0c46286d50ca2094417085e3102a014411682ac803f020c00f86d310e5007e0418009061e00540078b830a461864225801f0b1a119c373808b04aa04346a2825b03ce01b45ea880a803f061c0dd4015802a00241878083003e23847bf8811047608b423180030dce07f422680211e122b645b48e9b028609a2010c62f0dba3a9a00fc0150012094418780830c363b242e68de5011a1cac4698c6908f6146439e84bd11b21b9c045837d17a220440f38d45021a10c446083fd0bbe0d62004c01500420024470884f1d92173416185bd1bca1cb434d86c70f1617a446984bd060a1bac46c817110221d5c43d40098a46008404185f30622007c0f387f51d4a0de422a803110a60c14231832d0d660dd40048c69011604342fe40318622007c2e680830fea079c29185f308c20de41ba8009011604342268d62803f0084041801f102a1fe4230829a803f007c1888021010600c44298305045a0b0c231832b0b2e1acc46b8c690b8a12946b8844b118a022c67783fd046d00c600f85230dd6020c2308dd10e661944439867f0e5614e412b83110bde1734073822d03be066419882b9006216642e282b3109603c4617847b0a32059c167810d1db2116c1008156806335c430c808b08962f5200fc3110042020c22a803110a61fe441684610b9a14e40738199033a213401985b7003e35c47b2403387063cac4234031806220540f18800806300c4375887e8063115429186eb060a165c6c980e311ad008600a8311004218f47f68455059a1ca47a387f9045a000c81c8ae68043213c18283110586008418d8ea50f49008642782c3060a0c44408823b045a2cfc34a8c0515a10056041802101c200547bf808506fa) (q (ReplayFast.packedGroup 6 0x29611d86590005008625f8020803b24cc00e88ae814703bc00440a186ee02f401340938126000a04fcb790c5e2dca047c0011005023615f888080eb0c34095807480ff152c620407b952e01de508816315c901d612884a880e72abc5428b8880d301cc0348a77014201ec056407380e601d4567808d1436028c0e58ad880e702840478ad90146286c03983f10cd501d60468a1b01462b6403a8223162501d60468a1b01462b64050896b00ea15b4733821915f101d62a680a9014a08140468a1b01462b64050807706e601d203bc08d1436028c56c80a101520294102807700eb2bfc38080a100ea2c44563807f091101de046896b014202a40528205013e0ebc1a8848700ee1254563807f02d902a60468a1b01462b644b580a10a9a02a42ba856d0ac20ec458040a9811a286c0518d1715b1029603a8813079601d440983c306de023450d80a315b202844b580a503d20a7c13c40a5811a286c0518ad9014225ac27f820f15f102360508af9015a02844b5808c8143028412189e9103a01ec11d40a1848627a40548b09011f15d4589407592d601d41bb808f13d2090c40e8eb70ae607642ae821b04220f1c62284da811f01d44b58af9011e2b640518a1b011a02b2047ce671d6e15741d98218811b01cc110821d09fd01fe5638ae504c634840a58af080eb29dc034807500f7085c57c4075961202a44f48a7703b230ec53b8571162501a658480a51435014e14c89ca809b04d4073404b85561b143684049888e07fa023c645000d00be1198305065500a623a8a5480230944014801116320bcc58c8dcd0bf22c0c3db80f1147d00460148b03005e3734008801b08ba04dc01ec251191a003c2fc82ef05e633e40698507008e18c41044011805200bc12881691b9a003c2fc803d032a1bd4752813705de0bcc67c80c909ee141c0f6806d008e004201ec02f04a2368c0148dcd04a20a14024803d03ce0ba40de8b15016e3ca4249860708ba023406189fe809300bc09b8da0807b09440b480b111ca2c7c613402f84a200bc7c6871504a20a1c0b48f2905a500be128828b005e0bcc0f380b702a500be128828702d200a4007802f184e3be479482d300da023c3db843508e100be6e680290bf20ba40178b0306ea28fa017c251050e29cc17f8a60805309442fc802f005200f46e68049009602fc0b480ff0be20bcc0478439074e1172025c049007a00a4017825100962d8c179808f000e000c09d81f913d5012e01e8049005200bc1bb89ed04a2023c003800303f227ac05c813b02aa1b2a024c0bd1bee30140c3403d805200bc01e864101de11c201ec03d0ad215d401780490e9639fc12985f9078e02cc1da807e809300f42b4855f005200bc12880491cfe023c2fc813705de04643b940498052190401e802f0ad215d400785f90eea35c428081530dfe23a40248b45009601fc0f38356809729bc4f481f90ab501260148641007a09442fc800f1ae214040a9828b07ea0b240e985690ade00a412885f9014205540f583731b6500f62b4856f0abe00a4128800f0c8218640a18231050d00a6014803d009618a4091804880973e9c01ec0290bba094401e86291b42012c09584a8809700a401e86290036003c5c1845d19d62bda01ec03d005217742d282510036003c5c180490096034402686310792309c72a850703da03fc5b1802b06863e541a48128809b1174580404b805217741288287168a00f400d800f170611743cb40498052177401e82510a7a006c2fc82f309ee03fc5b1856106ee27b45a2812702a500f601485dd04a212a40768df6805317e40078251041200a40298407192e034c0928569087e005a014c01b0bf2003c128820915de2e0c017845d007a13dc290856905e63b3406f840b005201240c886f4809300bc00d807504a2041c5878a63115d00f6017800f0bf2012401e810309f100f6024800f1706006c22e85f90a7a33ac473803d0c6e046450c403d8092003c5c1801b08ba239c67583f507e60f140aa801703da03fc335803d0c5e2bda01ec53d007a15e2024c5f9001e0944104801b170600bc3a580d508160d0419f80171f1a01c473f8ebd19d6117402482ef13921682024c2e902562bda017c251001e01245c1801b089212142ed845d00960144766804d005e1d2c3938069002e0f0c237841a80d3094400780490892006c2ed8051090a012c766804d170611747c6802f0e9604ac0ab856913d900be5a281d31766363c0178796809b0944007828509da05ca024c3f5009209440b7804d01e601a414286f51e3e076c7fe406982de0134079825100d20bcc0248cd90372309c193877f04a2003c03d8913044a05a4124404d84a201a417980490bf205dc0bc8249031201320bcc5f902ee09441798c2704e205ce0bf804d823e0132079c5f900d20a7c12882f3184e01243bf832719b208340dc80f302f205cc37a416f8bf201a412882f30092028628b864107e6009c0bc816f0336062411c4069801e01b40f3832703da07ac6d0811b00560124007806d19b20944026850709ee17e420b800f02f608541a183f5004e01a40508657050905ee1b1841a820f04ac083875c82df03440b7810783a60a1a07fc251017e05a458f4069804e063405087548093094400780490096177c0f681eb00da079c083806100ce01a46d081871c22) (ReplayFast.packedGroup 6 0xd84041421992f6020a10ac7cb0105084e28b8082839f073c04141a18342020a108c9130105083e2f58082840b11fc04142018932020a0ffc3ef010507f664d808281d703ac04141fb9fd2020a0fccf6d010507de319808283e7197404141f186ea020a0f4ce2b010506be0d780828283153c0a041e59972020a0f1cd1b0105077e644808283b7325c04141d9899a020a0ebc571010507562b7808283a715ac04141d18ad2020a0e6c5670105072e2b280828393158c04141c78a7e020a0e1c53d010507062928082837f148404141bd8a9e08ea0dcc54f09a506562ba8082830f0fd4041416987e6020a0adc3f1010504a62bd8082822b15dc04140b381ba056a049c25d0165020608a808119ca024a08ac0810259040e18480de81ab045c1cf40c982d20352000ce6f000102a62a4818680ab100c02a407f863601fa041c1b9010602a406488e1022a040c43d84630252403208ac1b90152032421d8898810702a42338082815323040678195019206f408a884f015237ca08ac5db01920c24200867d022a0d640868ea31132365c2258ccb0e4a37c20dec0c906120d2c470419581922304067887b088e213c18481bd11c211940ca865117b106f6223884f08d62eec40881bd020622620dec0c90b9202a62258fdf0151020e04180c883730c2406440118022001a096c08d18e100a60148a5280971524025401195fa04ac01d819b05ee39540088afd025a066c6378b2e802308ac3a58ef90d9a2b14008419b8006066c0fc89fa8337066c57e81090569066e06d8b8081cf10843bc8fc68163039c0588b1881ab035422680de80db01b471640bd999e15fa05dc0bd017602bc52d404d825601320ccc59d1f91065e5488bb502c22af20cac7250e662f720c4c6d50e4a09f201ec12303f60c3401e416988a605a20c3c46f07c501262fb8751009102562238094830b113c067413f827e0514447400188de3a142fa800101160fc41ba821d1a45060e23285fe82ff11bc692417188da28546b4414d811a3722094cc690c9a09f2081c0811ba503fe3a180b481f30c646a5806101f1039e58c823f037903461868010811b17742ed808d0bb6053407383050bb605342de85dd02520afc2ec81030b320cb435a869b1e7a05c407f81c101a105362ed81830b7217740a6830902fd060e2ee85db011905fe7d08b22811b03147ce808d115e006c049c081012502361868453061236c400387250c4e18a43288b9103060cb4231808c82f704dc0034179889e1a420bbc141048d01561b389b28013002402a41738012290a0b7c00906a905b600488fa82d300244204157801227220a5c00919d505060048d34826f002432041298012220a093c0090ff90496004883a823b002445341198012238a083c0091115040e00488ee81ff002447940f3801223e2078c009062903be004886881cf002442b40df8012216a06ec00908b90356004884481a3002447540cb801221f2064c00911bd031600488c28187002442840bf8012226a05ac0090b9502ce12f802a8147047421a8aec811f00241af40818012191a035c009149500ee0048b0c805f002405a40218346096200ecbb508ee2ec200ac0090c860312004c03b0012008400a82fb0dce078400e85f3019e231404587f102ee0ff42318782804300ec004802110a5005600e802e801301ac00e80091122033c01088470fc60054460406b803a0024067806b01661b9c04087e3089a023c125889880d70bec0f0801d019e032c03580a30dce2f3c356808080d7007400a80ce80770074067803b17c201aa051c021109d01ae00e8009016500ee00e80cf08c2002403585f30dce00ec1be844d0a3e028c33c88910b9a02fc43988f717aa1b4c3968733100634fc35086c70ca215041fe85870b2a05dc43582bf1d960a4c25d81991b4a225c7e281f3066102fe00e8009019e11342f986791122118443986d31a7e0ff40bb834b10d5028e00e80cf00122f8444c406b803a028c373808b00d6033a051c0b7003a00240518834816f0bec3a340938476024a00ac2fb08c60b7400a40b3804220d200ec45917ce03bc448802107120bec00e846d053a40b422285b3021a0b7c5fd86b101661a2418981e51d361d74095832d0572299a059c2df17f61ac431e874920160a9443d8bbb0ff500765f38021003a148c6078846803b2f9c01080b3003a1dd442c40b380422f9c3ba8854815704e405540a988a600ea051c3050e2500be004889c80430b0c05b80a901463f342de8261019e002405c83050466144c01780b300421ad429385c5112e0ffc435846f028102a605480ef017d02a616180a3016e16f400482450466144c05480210bb2225a054c5bd04c20914119851309d600bc44f802111421adc35a86b308c6225c37186c718d2150c25a84bb204615542ac858d09ca11dc21440a3816e098416180a90d2a0b342df80a3084a118c05c85dd0012226406e86e91e4a200c1168c10814702dc06780a301de124405fc245112102a605b80a90c7a028e12280a3113102a616180b704c22b9c74d80a91aae02fc0cb8b270186061446940c383262a1c2f985230a7a2d4c30b8119025e27ba054c149015102fe5c58477170d00862e78020816f028c05b8245113902e617c8117129902de161830508ca409a059c8350d3a2252054c305000d))) (q (q (ReplayFast.packedGroup 6 0x20400b8059004a002c752805d059a11545be802b860a0322005c025011e01640328e85023e046c72a802b011a02040e1863b0c6a095c7668bc7001600f41c982b70d2a00d201ec11b023e02040e1890301f239fc03081dd02ba056c0484025811e047c08d80591caa00ac0468081038618d40318025057211541c9805b1d9a00f4481806700c206ac01ac035034900f62018e55011a02040e1863b002e095c036803d082a03fc06e402580c604ec047811f0236016472a802b011a02040e1863b002e12ac742806904ae3b345e3800b01ba00940ad81dc80170f24005836509620852034c059059a2b7a031c08f0102005c0314065859a115456f406380ba037202cc08f09560ba418c82cd08aa016403281570102005c0314065811e0c6422a82cd15cd018e0d6821f01b90166047831908aa0b34174811f0102070c2558ae702ae01640ae84ff0359016639381a714d9007e0408277002a029400f84610bfd015609b811480a73a6c072403f851e00a201ec5e300aa0ada01cc46501e500960f8807d013a018c03281c1038e056c1bf842b025203840f9802503d60bac01c8435023600ac1a6833d09ae02d46068b5f041100e60f881eb0382056c1bf80e104460ce408d819c804b115c0124029802600a401f85dd1fce014c2ee803d00d6010401c85b91ee2202a01cc5f51bce3a947ce8dbd03ce00e402f812f0272046c0d18e570296279c0e980ea80a7177401e8041009722440bc80ce807f004c01f802880833a1401fc31d063200fc2278c8702f2200a014c02910ea01040358013061205e4231818900021944197822d100100a60208029019d0106009830919ca01041668455000e2b9c6fe812f02922a1c55889f117160584021c477171a0f445c3404180260c24003804119ca22040bc830d10d900d60ea81e70bba1cdc1b8809700b600d43b440138196004c03580428027004c021cce50189004e01f80430026030c16180b8802700fc021811705ae118c2ee80410a9217d4007824f018a3a14237831d0096052c06e80891576393c00981d10781012e2378e850bea07c40bf81af045e01f462f861e808702fc18c8e850189010600b846d0052154201fc5dd019e00f60148fa4805b2a842df8a94805304dc035801680332a8c53e815f144d005e236801700322eec5f28f310896008e0628c871015006600b802d02e217d400c867d1faa115416684f5152e06b402080768033005c01681710bea19ec0738773003207440204019802e00b407387730cf60e240b880230bea40bc00c82cd176600f41b584c100a6072479c4019802e3b0c1c4902f1d1a00b40738773041619ec6b485b30b3a3cc40b885f51492115401e861f0982059c10881c90032199c4df87891492115419482610c3e2bb413f80e9005100b600b8f31002e00b40a480d2805b052400b802d028600fc021808e807f10240a184011c92005c01f8043846a04246628df7043100fe00b85bf01c60b0c423402d9ad2005e00b8cd7002e077c098813b027a06ec0ca80d8802f005c01681230896043406286fd0e323624448402d805a00fc095812302420164097804302ea05f4025828b0b7d010e01f802d024604840348043198a0862021c03f005a048c0908069025e3a6c0958eef002e070c2fa818b0086023c0df8a6704ca211a034c059038617d4473804b008607441f3404b8a0e406452740438712083201fc02d002e17d458083f902de2b5c58083f903a207540208a1d143203140e28473061201a453a8af104d604d4502402d802e0aec481842100c22eec0dc82a71a9600b41fc81d51e72012a016c017120601842108bbb1a960a9c0dc81c31b820aa415d85f5086e10e407e82a30332023c051816f15a22b2c50982071015005e0e185f5192a390c20082e701ae29cc016806119b2010c4e28bbb1b820a8c04780b5037e2f9c21c8131027604f400b80a302de07540388ad1036e2b2c509803f13c100b60e18e4305ce32542008f7b0bea338c0eb802d0712048c04a8085011e02d40cc80a31fc2392c0df82131d1a317c24e402d87120b9c06b81c31c860c7407b8067029a075c64a8ce314e610042fa802d1ef6176c220813d0136115404781ad079a027a04dc00f0136076c19c820083af070c72182e7080229cc64a8ce303ae075400c83f9035a10e47e483290145076e09e8282839717fc11841b98bba076a0d3c3f9160201041e384f703a202041fc8b0104ee084a021c00f04ea010a0b2c5f902ae3954075409f813e28c40b28add1b0e2a0a053c0a713d5012e777804a81070c9419182a70105058e0e5804081e7118c0794107805e069c08383171bce04bc57e41078466000c0dc8d43005e02040d382f708aa2e0419582171af61ad435986b1146a2ac4350864d1792058c0af87591fe203bc33a8106826704cc311405f8382017a041d001010502062a78080802b153c00a40b18162020a05ec0bd010502ee05d8082812b0254041417f82fe020a000c00101050346068808282ef153c0bb4239995a020a052c54f014906760ce8082802f005c04140e181c2020a023c54f008d017602e808283df07bc041401f8a9e007a11bc369010508c62a786708037006c041422f8b56020a112c6e10105088e2628082800b001404142218c72020a10fc5a30105087658c80828437) (ReplayFast.packedGroup 6 0x18c10d801b049e198c010401180220002006c001001a00461848056801b004400a812f001a001c51981931a022e8c10e8058801b16840cb80af07a22e8c0b58c05001a011200acb0f0023001c00281c70002113c22980cf011601441c481c103e607fc05580568013001c000830900ae0024186803b15fa05140a481f3003e2e8a004c007059a11545738145029207cc00f8010800b00041848465000e015c2e68001000a137428d861d01161cac0ad864d1be2112c581814503e5001600085b904f61802000c00508be0004034802b0012037c1618273204d0026003800500d200d422f80010056019439687330d8e194400c844b021e00740f181fd045612ec197801505ee017c004401d800a00ac0348001006a037400cc00710e61b4c22f8019011611344b0898700222c3c1fe810d0bc608dc671841f0b410066003820f005d004622a80fa800b01a4015803900220014003859b174a02ec74d81310292051c6718a4511ca2702008c0690072000401580df0b360b0c0164005800e118400e8bb502b6089a000c007000203440088005011607040f1837f12e2014c57e401180d2033a002c00700d20004068803900ca1cac6348763017d00060348005007200440848bb9000e001403481fd00720194398864f00020fa40a584788003001c0348035000a004407681090d0e04040e38e9b00aa06fc141804f0002178c01d4011800e37dc05e400580d200e40338019174a00d400380051a0210545198224800b001c4e18011145600140e688a30336052402b4019803204040064019800e05ac66780bb015e0794112803509e6104c2068032801b03b40848687007600dc127813f0ea22a4c37d8149001a0062033ce9b00d200e4050822901da1a1c032872b17be019c067406980d23f940624069805611945898469018900460088afc80cf13a405f40659bca00aa031c007037e071c0b481d900a9017600381a103f207ec71a81e880b7001c00981f6803f114c04540018002007a02ac00100a900f6000803c8073000401c40598002020a02bc00102f500ce000803280a700042c84051800234f2026c0010fdd012e00087e6809300043a9404780022292021c00111e10106000881a807f00043ec403b80020c8a01bc001064900d60008470806300043ff402b80020462014c0011151009600088ec8047000447e40218002235a00dc00111b9005e1278a93183e0aca008c12f0021004e0008136801f36c461a8cee800300fc0008013000e005c067800f0002001c00b8463057e031400d80dd0296022474d8d8f17122df40ab8b8a801f000480580be8003001c00b8001001e008422f8463029a16e47b888168043001c00b80cf0612003c0008007002e06140148189051e194419684551f3a008a007c001000e005c025400186123a1423785db000e005c0c280011e92006c06e8021001e0c34128805100ea3d62010c2cd08aa2ddc172807315c6064c59b401b9d0a0c6c2378f49000e070c2fa817f0382056c00d85a9059a11540d640019d0a001c00b81850042118c06a800100820c7a010c007002e033a00fc325064603c40108191152500661dc839d011500564ad8124800f001c00f80c4800f08cc0038531004a188c099872f0dc612ec00f8019000e14c430d8dd7200a0054045803102d90096232800680330064003861b0466007c01282f7011e09dc00a8003051a014c3998afd0ca20c8c10b8331088e093c02489ff0572013414340258e26001a00cc007016e006408e8309100900660038531199a1ccc328823300760cba003c019000e020405f801f8b720eb200cc0071e6e00a2003c119000e0c24023830d01822272003c00700d600ba003c08104ee0094003400b9b7a379c752812f161d001e08380068013007c015844b001604dc0478043003200d40918cf905e2034c22f8057001240e474d818f006d00264ff8c2f0011015e3358f27000608740e581408087047c0f682f0806b00ac06e801f8056112c00581370032023c02b801f00862bf481c8034808704dc04784ab006a40e40fb803d826e056c0f8837f03de0ba44ff4035826e078a016c5bf171900ae0058137011e0444016802b01b6023c0de820e8057023c0058111005600b409b8329000640e4587402d826e023c01685bf0d2a3c940018233041e00ac587402d811e2e2c1848177041e00aa012c309060a03ba00cc0190016023c0128e4f206e01f41784025801604dc00c808f004a3afc6a580030d2a273a012c0ad026e0bc40ac8071089602c400a818304610066005808f1d4a0b3422a8019026e2b9a00cc08f1d4a1154166800b026e3a6c00c8131171611cc021401999f239340c78217000607d4593400b811e12ac040800b0032047c0128e4f015e05347c681e700ba0f5c24183d902d616cc04981bf036a0d0a012c08f0102006408d8025029a04b40f3807f03a60592012c025007e1152012c00b011e020400b85bf20720c241828103024e118c1168b410006055c5a340198016023c04081c3002e12ac67c8d991e460b3422a8e9b2072063c01280190326021c6fe859f05e6141c0544025815a02bc2d4816b038204140594019804a07d400c4025805a28840af8a7a8017023c0058d991e460b3422a80350e4e054c056802500f500d6524802595be055c573400b811e)) (q (ReplayFast.packedGroup 4 0x1c00185f900020c2402b800d019e248c04581f1041e0b8c0a48afc801b000c0008009000a16e45e18fd11ee20102001c02f000e0034008814902a2005400180610032073c00b4019800e061c04c8017806e2bf2001c015001a0004008814f001200140aa8003004e006412782890bc2017400b8c1f01ea01e425d870f004900660038015001205540018027001a00440a7824f05120604225800105ee37c438c8bfb0e3e1b1c390868d027a052400285b9003206fc00d81a9003a011c12780f51c6e06c406389fe803b093c144818104c214740f084b314ae0b7c0cf810b007d006e00381c70b72225c089822b15fa25c4110823902c627fc07a8042803300540048155001a00440a7824f05120604225800105ee37c4390868d0292098400285b90a3a006444b8023009a0784089870f096607140748a5680330004008851d002a00240aa800d029e093c144818108960bdc6f8871917f61c7c36387210d1a052400285b90cc606a4014804b03c212cc1018a5702e60b7a001c007001a00440a78009049e0a240c0844b00020bdc6f8871917f61c7c36387210d1a05440a480050366068440f818d000614740538a570032198c014804b03c20b7c0b982028033098402680e8802b001c006844b0002004417b8df10e3e1b1c0a78009000a) (ReplayFast.packedGroup 2 0x4c0008005001a033c22786fd0e4a1944391864f0e32323c38f86c70d36000c1848057061a004400485b9000e118c7b8808b08f2002c0078031009232641f68595019a0b0c811826d0cb607141994007800e000c2fc81c103c60dfc102805b00de40e401e8afc8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23851 : (runProg 6 (evenMask 217) (s23851,get4 s23851 0) p23851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h44 h48 h60 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u48 (R u44 Z2248 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2254 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2259 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2261 44) 48) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5212 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1100 22),(R Z6880 u64 64),(R u22 Z1100 22),(R u22 Z1100 22)⟩,(R u121 Z2121 121),(R Z3180 u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z5473 u43 43),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1333,(R Z7237 u64 64),Z1333,Z1333⟩,(R u121 (R u117 Z2544 117) 121),Z3467⟩,⟨⟨(R u68 Z577 68),Z5862,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,(R (R Z7467 u16 16) u64 64),Z1507,Z1507⟩,(R u117 Z2748 117),Z3835⟩,⟨⟨Z864,(R Z6398 u64 64),Z864,Z864⟩,⟨(R u117 Z1903 117),(R (R Z7704 u31 31) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2911,Z4364⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5305,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,Z6948,Z1175,Z1175⟩,(R Z2240 u108 108),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z5553 u43 43),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1377,Z7309,Z1377,Z1377⟩,Z2611,Z3575⟩,⟨⟨(R u78 Z634 78),Z6050,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1601 u96 96),Z7514,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u117 Z2780 117),Z3877⟩,⟨⟨Z952,Z6486,Z952,Z952⟩,⟨Z1945,(R (R Z7786 u31 31) u64 64),Z1945,Z1945⟩,(R u121 Z2935 121),Z4496⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5355,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1233 u96 96),(R Z7026 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2342,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z384,(R (R (R Z5757 u42 42) u43 43) u106 106),Z384,Z384⟩,⟨(R u60 Z1403 60),(R Z7400 u16 16),(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R u60 Z2675 60),Z3641⟩,⟨⟨(R u78 Z690 78),(R Z6174 u16 16),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1703 65),(R Z7634 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2836 117),(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R u4 Z986 4),(R (R Z6598 u31 31) u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1976,(R u57 Z2953 57),(R (R Z4576 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5407,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1288,Z7131,Z1288,Z1288⟩,(R u48 Z2404 48),Z3375⟩,⟨⟨Z436,(R (R Z5785 u42 42) u106 106),Z436,Z436⟩,⟨(R Z1473 u31 31),(R Z7438 u16 16),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u53 Z2725 53),Z3776⟩,⟨⟨(R u15 Z718 15),(R Z6318 u16 16),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1797 103),(R Z7672 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2895,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R Z6783 u16 16),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,(R u103 Z2026 103),(R u121 Z3040 121),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5248 u42 42) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1151 u31 31),(R Z6902 u16 16),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u121 Z2128 121),Z3196⟩,⟨⟨(R u22 Z238 22),Z5505,(R u22 Z238 22),(R u22 Z238 22)⟩,⟨Z1338,(R Z7248 u31 31),Z1338,Z1338⟩,Z2576,Z3528⟩,⟨⟨(R u68 Z589 68),(R Z5970 u16 16),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z7476 u16 16),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,(R u117 Z2752 117),Z3854⟩,⟨⟨Z892,(R Z6414 u31 31),Z892,Z892⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7727,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2918 57),Z4376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5312,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z6972,Z1181,Z1181⟩,Z2316,Z3244⟩,⟨⟨(R u4 Z347 4),Z5576,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1386,Z7340,Z1386,Z1386⟩,Z2635,Z3594⟩,⟨⟨(R Z651 u79 79),(R Z6098 u64 64),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1617 32),Z7525,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2785 117),Z3881⟩,⟨⟨Z964,Z6502,Z964,Z964⟩,⟨Z1954,(R Z7807 u64 64),Z1954,Z1954⟩,(R u121 Z2939 121),(R (R (R Z4554 u42 42) u43 43) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5374 u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1242 57),(R Z7038 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2347,Z3317⟩,⟨⟨(R u1 Z398 1),(R (R Z5763 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1423,(R Z7412 u16 16),Z1423,Z1423⟩,Z2698,Z3675⟩,⟨⟨(R u78 Z694 78),(R Z6230 u64 64),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1734 u36 36) u42 42),Z7641,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u117 (R u103 Z2846 103) 117),Z4234⟩,⟨⟨(R u68 Z999 68),Z6614,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u103 Z2008 103),(R u121 Z2981 121),(R (R Z4584 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5417,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1305,(R Z7189 u16 16),Z1305,Z1305⟩,(R u103 Z2438 103),Z3384⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),(R Z5795 u43 43),(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨Z1487,(R (R Z7444 u16 16) u31 31),Z1487,Z1487⟩,(R u53 Z2732 53),Z3784⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u31 31),(R Z6338 u16 16),(R (R (R u15 Z729 15) u16 16) u31 31),(R (R (R u15 Z729 15) u16 16) u31 31)⟩,⟨(R u103 Z1808 103),Z7682,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2899,Z4298⟩,⟨⟨(R u117 Z1065 117),(R Z6790 u16 16),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2030,(R (R u60 Z3074 60) u64 64),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5273 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1158,(R Z6935 u16 16),Z1158,Z1158⟩,Z2230,Z3205⟩,⟨⟨(R Z277 u86 86),(R (R (R Z5542 u42 42) u43 43) u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1349,(R Z7289 u64 64),Z1349,Z1349⟩,Z2601,Z3536⟩,⟨⟨(R u15 Z612 15),(R Z5994 u31 31),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u78 Z1536 78),(R Z7486 u16 16),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2756 53),Z3861⟩,⟨⟨(R Z913 u86 86),Z6442,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,(R Z7738 u31 31),Z1924,Z1924⟩,(R u57 Z2926 57),Z4406⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5325,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1191 32),Z6982,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2321,Z3256⟩,⟨⟨(R u68 Z366 68),(R (R Z5664 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1390,(R Z7352 u64 64),Z1390,Z1390⟩,Z2659,Z3614⟩,⟨⟨(R u78 Z682 78),Z6118,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z7567,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,(R u53 Z2808 53),Z3885⟩,⟨⟨Z969,(R Z6534 u31 31),Z969,Z969⟩,⟨Z1965,(R Z7841 u64 64),Z1965,Z1965⟩,(R u121 Z2943 121),(R (R Z4559 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5380 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1268 121),(R (R Z7073 u16 16) u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2356,Z3339⟩,⟨⟨(R u65 Z418 65),(R (R Z5774 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1444 u124 124),(R Z7424 u16 16),(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R Z2713 u124 124),Z3738⟩,⟨⟨(R u78 Z698 78),Z6262,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1761,Z7649,Z1761,Z1761⟩,Z2878,Z4250⟩,⟨⟨(R u68 Z1008 68),(R Z6650 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u103 Z2012 103),(R u60 (R u57 Z3003 57) 60),(R (R Z4588 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5444 u42 42) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1317,(R (R Z7193 u16 16) u31 31),Z1317,Z1317⟩,(R (R Z2450 u79 79) u112 112),Z3415⟩,⟨⟨Z493,(R Z5810 u43 43),Z493,Z493⟩,⟨Z1497,(R Z7450 u16 16),Z1497,Z1497⟩,(R u117 Z2738 117),Z3803⟩,⟨⟨(R u1 Z819 1),(R (R Z6348 u16 16) u64 64),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1854 68),(R Z7687 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2903,Z4310⟩,⟨⟨(R u22 Z1077 22),Z6827,(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R u103 Z2059 103),(R u57 (R u53 Z3123 53) 57),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5281 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R Z6942 u16 16),Z1164,Z1164⟩,(R Z2236 u108 108),Z3209⟩,⟨⟨(R u103 Z317 103),(R (R Z5547 u42 42) u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1372,(R (R Z7298 u16 16) u31 31),Z1372,Z1372⟩,Z2607,Z3563⟩,⟨⟨(R Z624 u14 14),Z6022,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1592,(R Z7503 u31 31),Z1592,Z1592⟩,(R u53 (R u22 Z2760 22) 53),Z3873⟩,⟨⟨Z917,(R Z6458 u31 31),Z917,Z917⟩,⟨Z1935,(R Z7758 u64 64),Z1935,Z1935⟩,(R u121 Z2930 121),(R (R Z4476 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5334,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z7000 u64 64),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2330,Z3261⟩,⟨⟨(R u68 Z373 68),(R (R Z5670 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,(R Z7387 u64 64),Z1394,Z1394⟩,Z2665,Z3619⟩,⟨⟨(R u78 Z686 78),Z6146,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1689 65),Z7586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2821 53),Z4194⟩,⟨⟨(R u4 Z978 4),(R Z6566 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z7852 u64 64),Z1972,Z1972⟩,(R u60 (R u57 Z2947 57) 60),(R (R Z4568 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5389 u43 43),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1276 121),Z7089,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u78 Z2384 78),Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z5779 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1453,(R Z7431 u16 16),Z1453,Z1453⟩,(R Z2717 u124 124),Z3759⟩,⟨⟨(R u78 Z702 78),(R Z6302 u16 16),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1765,(R Z7656 u31 31),Z1765,Z1765⟩,(R Z2884 u64 64),Z4258⟩,⟨⟨(R u68 Z1015 68),Z6694,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u103 Z2021 103),(R u121 Z3036 121),(R Z4619 u43 43)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5467 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R (R Z7201 u16 16) u64 64),Z1328,Z1328⟩,(R (R u48 (R Z2478 u16 16) 48) u64 64),Z3424⟩,⟨⟨(R Z541 u79 79),Z5837,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1501 32),(R (R Z7458 u16 16) u31 31),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u117 Z2742 117),Z3827⟩,⟨⟨(R u65 Z849 65),Z6362,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7694,Z1871,Z1871⟩,Z2907,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u22 Z1090 22),(R Z6847 u64 64),(R u22 Z1090 22),(R u22 Z1090 22)⟩,Z2072,(R u121 (R u117 Z3149 117) 121),(R (R Z5198 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5225 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1101 22),(R Z6882 u64 64),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u121 Z2123 121),(R Z3181 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5479 u43 43),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1335,Z7238,Z1335,Z1335⟩,(R u121 (R u117 Z2550 117) 121),Z3488⟩,⟨⟨(R u68 Z580 68),Z5864,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u22 Z1509 22),(R Z7471 u16 16),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u117 Z2749 117),Z3837⟩,⟨⟨(R u22 Z871 22),Z6406,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u117 Z1905 117),Z7719,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2914 57),Z4366⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5306,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R Z6958 u64 64),Z1177,Z1177⟩,Z2241,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z5557 u43 43),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1379,Z7332,Z1379,Z1379⟩,Z2613,Z3577⟩,⟨⟨(R u78 Z635 78),(R Z6066 u31 31),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7516,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2781 117),Z3878⟩,⟨⟨Z954,(R Z6492 u64 64),Z954,Z954⟩,⟨Z1948,(R (R Z7793 u31 31) u64 64),Z1948,Z1948⟩,(R u121 Z2936 121),Z4508⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5359,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z7033 u64 64),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2344,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z387,(R (R (R Z5759 u42 42) u43 43) u106 106),Z387,Z387⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z7401 u16 16),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,(R u60 Z2677 60),Z3644⟩,⟨⟨(R u78 Z691 78),Z6194,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1706,Z7637,Z1706,Z1706⟩,(R u117 Z2843 117),(R Z4218 u43 43)⟩,⟨⟨(R u4 Z987 4),(R (R Z6600 u31 31) u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u103 Z2004 103),(R u57 Z2955 57),(R (R Z4581 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5408,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1299,Z7134,Z1299,Z1299⟩,(R u48 (R u15 Z2405 15) 48),Z3376⟩,⟨⟨Z440,(R (R Z5788 u42 42) u106 106),Z440,Z440⟩,⟨Z1475,(R Z7440 u16 16),Z1475,Z1475⟩,(R u53 Z2726 53),Z3778⟩,⟨⟨(R u15 Z720 15),(R Z6322 u16 16),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1802 103),Z7674,(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2896,Z4282⟩,⟨⟨(R u53 Z1038 53),(R (R Z6784 u16 16) u31 31),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u103 Z2027 103),(R u121 Z3041 121),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5268 u42 42) u43 43) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1153 u31 31),(R Z6916 u64 64),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R Z2131 u106 106),Z3197⟩,⟨⟨(R Z250 u14 14),Z5508,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1339,(R Z7256 u64 64),Z1339,Z1339⟩,Z2581,Z3530⟩,⟨⟨(R Z595 u108 108),Z5974,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u22 Z1518 22),(R (R Z7478 u16 16) u64 64),(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2753,Z3858⟩,⟨⟨Z899,Z6418,Z899,Z899⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7729 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2920 57),(R (R Z4382 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5313,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z6973 u31 31),Z1182,Z1182⟩,Z2318,Z3245⟩,⟨⟨(R u4 Z353 4),Z5583,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1387,(R Z7342 u64 64),Z1387,Z1387⟩,Z2647,Z3595⟩,⟨⟨(R u78 Z679 78),(R Z6100 u64 64),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z7528,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u117 Z2787 117),Z3882⟩,⟨⟨Z966,Z6518,Z966,Z966⟩,⟨Z1961,(R Z7814 u64 64),Z1961,Z1961⟩,(R u121 Z2940 121),(R (R (R Z4556 u42 42) u43 43) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5376 u42 42) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1248 57),(R Z7068 u16 16),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2348,Z3319⟩,⟨⟨(R u1 Z401 1),(R (R Z5764 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1441 u96 96),(R Z7413 u16 16),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2699,Z3691⟩,⟨⟨(R u78 Z695 78),(R Z6234 u16 16),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7642 u64 64),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u117 Z2847 117),Z4238⟩,⟨⟨(R u68 Z1002 68),Z6618,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u103 Z2009 103),(R (R Z2998 u106 106) u124 124),(R (R Z4585 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5421 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1310,(R Z7190 u16 16),Z1310,Z1310⟩,Z2439,Z3385⟩,⟨⟨(R u78 Z472 78),(R Z5805 u43 43),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1490,(R Z7445 u16 16),Z1490,Z1490⟩,(R u53 Z2735 53),Z3787⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z6340 u16 16),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1815,Z7683,Z1815,Z1815⟩,Z2900,Z4300⟩,⟨⟨(R u117 Z1067 117),(R (R Z6792 u16 16) u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u48 Z2044 48),(R u57 (R u53 Z3110 53) 57),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5275 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z6936 u16 16),Z1160,Z1160⟩,Z2232,Z3206⟩,⟨⟨Z281,(R (R Z5543 u42 42) u106 106),Z281,Z281⟩,⟨(R Z1363 u31 31),(R Z7291 u64 64),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2602,Z3538⟩,⟨⟨(R u15 Z613 15),Z5998,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u78 Z1545 78),(R (R Z7487 u16 16) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 (R u22 Z2757 22) 53),Z3862⟩,⟨⟨Z914,(R Z6446 u64 64),Z914,Z914⟩,⟨Z1925,(R (R Z7740 u31 31) u64 64),Z1925,Z1925⟩,(R u57 Z2927 57),Z4408⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5326,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z6983 u31 31),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,Z2322,Z3258⟩,⟨⟨(R u68 Z367 68),(R (R Z5666 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1391,(R Z7353 u31 31),Z1391,Z1391⟩,Z2660,Z3615⟩,⟨⟨(R u78 Z683 78),Z6126,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z7576,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,(R u53 Z2810 53),Z3886⟩,⟨⟨Z970,Z6538,Z970,Z970⟩,⟨Z1966,(R Z7842 u64 64),Z1966,Z1966⟩,(R u121 Z2944 121),(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5381 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1270 121),(R Z7076 u16 16),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u48 Z2362 48),Z3341⟩,⟨⟨(R u65 Z421 65),(R (R Z5775 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z7425 u16 16) u31 31),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R Z2714 u124 124),Z3739⟩,⟨⟨(R u78 Z699 78),Z6278,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1762 u106 106),Z7650,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2880 u64 64),Z4251⟩,⟨⟨(R u68 Z1010 68),Z6658,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u103 Z2013 103),(R u57 Z3010 57),(R Z4592 u43 43)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5453,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1322,(R Z7198 u16 16),Z1322,Z1322⟩,(R u48 (R u44 Z2455 44) 48),Z3417⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5812 u43 43),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1498,(R (R Z7452 u16 16) u64 64),Z1498,Z1498⟩,(R u117 Z2739 117),Z3806⟩,⟨⟨(R u65 Z840 65),Z6350,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z7688 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2904,Z4312⟩,⟨⟨(R u22 Z1078 22),(R Z6828 u64 64),(R u22 Z1078 22),(R u22 Z1078 22)⟩,(R u103 Z2062 103),(R u121 (R u117 Z3136 117) 121),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5284 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R Z6943 u16 16),Z1165,Z1165⟩,(R Z2237 u108 108),Z3211⟩,⟨⟨(R u103 Z323 103),(R (R Z5549 u42 42) u106 106),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1373,(R Z7303 u16 16),Z1373,Z1373⟩,Z2608,Z3566⟩,⟨⟨(R u78 Z631 78),(R Z6026 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1594,Z7510,Z1594,Z1594⟩,(R u53 Z2761 53),Z3874⟩,⟨⟨Z924,Z6462,Z924,Z924⟩,⟨Z1937,(R Z7765 u64 64),Z1937,Z1937⟩,(R u121 Z2932 121),(R Z4478 u43 43)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5338,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z7008 u31 31) u64 64),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,Z2334,Z3263⟩,⟨⟨(R u68 Z377 68),(R (R Z5671 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1395 32),Z7392,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2666,Z3620⟩,⟨⟨(R u78 Z687 78),Z6154,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),(R Z7587 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2833 117),Z4196⟩,⟨⟨(R u4 Z980 4),(R Z6568 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1973,(R u60 (R u57 Z2948 57) 60),(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5395,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1277 121),(R Z7109 u31 31),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u78 Z2394 78),Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z5781 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u31 31),(R (R Z7433 u16 16) u64 64),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R Z2718 u124 124),Z3761⟩,⟨⟨(R u78 Z703 78),(R Z6306 u16 16),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R Z7659 u31 31) u64 64),(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,(R Z2885 u64 64),Z4266⟩,⟨⟨(R u68 Z1016 68),(R Z6698 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u103 Z2023 103),(R u121 Z3037 121),Z4632⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5469 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1329,Z7204,Z1329,Z1329⟩,(R u57 (R u53 Z2512 53) 57),Z3427⟩,⟨⟨(R Z544 u79 79),Z5855,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R (R Z7459 u16 16) u31 31),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,(R u117 Z2744 117),Z3828⟩,⟨⟨(R u65 Z851 65),Z6370,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1877 53),(R Z7696 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z2908,(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u22 Z1093 22),(R (R Z6855 u31 31) u64 64),(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R Z2082 u112 112),Z3158,Z5204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5230,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,(R Z6886 u16 16),Z1129,Z1129⟩,(R u121 Z2125 121),(R Z3182 u64 64)⟩,⟨⟨Z225,Z5498,Z225,Z225⟩,⟨Z1336,Z7244,Z1336,Z1336⟩,(R u121 (R u117 Z2551 117) 121),Z3498⟩,⟨⟨(R u68 Z583 68),Z5865,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R (R Z7473 u16 16) u64 64),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,(R u117 Z2750 117),Z3840⟩,⟨⟨(R u22 Z882 22),Z6407,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u117 Z1907 117),Z7720,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2916 57),Z4368⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,(R Z6970 u64 64),Z1178,Z1178⟩,Z2295,(R Z3237 u31 31)⟩,⟨⟨(R u4 Z341 4),(R Z5558 u43 43),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1381,Z7333,Z1381,Z1381⟩,Z2623,Z3589⟩,⟨⟨Z644,Z6070,Z644,Z644⟩,⟨(R (R Z1603 u79 79) u96 96),Z7518,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u117 Z2782 117),Z3879⟩,⟨⟨Z958,Z6494,Z958,Z958⟩,⟨Z1951,(R (R Z7795 u31 31) u64 64),Z1951,Z1951⟩,(R u121 Z2937 121),Z4510⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5361,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1235,(R Z7035 u64 64),Z1235,Z1235⟩,Z2345,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5760 u42 42) u43 43) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z7407 u16 16),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R u60 Z2681 60),Z3647⟩,⟨⟨(R u78 Z692 78),Z6202,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1712,Z7639,Z1712,Z1712⟩,(R u117 (R u103 Z2844 103) 117),(R Z4220 u43 43)⟩,⟨⟨(R u4 Z989 4),Z6602,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u103 Z2005 103),(R u121 Z2977 121),(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5411,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1300,(R Z7136 u64 64),Z1300,Z1300⟩,(R u48 (R u15 Z2411 15) 48),Z3380⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z5792 u43 43),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1476,(R Z7441 u16 16),Z1476,Z1476⟩,(R u53 Z2728 53),Z3780⟩,⟨⟨(R u15 Z723 15),(R Z6326 u16 16),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1803 103),Z7675,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2897,Z4290⟩,⟨⟨(R u117 Z1062 117),(R Z6787 u16 16),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u103 Z2028 103),(R Z3050 u124 124),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5269 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1156,(R Z6917 u16 16),Z1156,Z1156⟩,Z2226,Z3198⟩,⟨⟨(R u78 Z263 78),(R (R Z5522 u42 42) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1340,(R (R Z7264 u31 31) u64 64),Z1340,Z1340⟩,Z2582,Z3531⟩,⟨⟨Z599,Z5982,Z599,Z599⟩,⟨(R u78 Z1532 78),(R Z7483 u16 16),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2754 53),Z3859⟩,⟨⟨Z905,Z6422,Z905,Z905⟩,⟨(R u117 Z1914 117),(R Z7731 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2921 57),(R (R Z4384 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5317 u42 42) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z6979,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,Z2319,Z3246⟩,⟨⟨(R u68 Z361 68),Z5586,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1388,Z7343,Z1388,Z1388⟩,Z2648,Z3596⟩,⟨⟨(R u78 Z680 78),(R Z6110 u16 16),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z7530 u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,Z2806,Z3883⟩,⟨⟨Z967,Z6526,Z967,Z967⟩,⟨Z1962,Z7838,Z1962,Z1962⟩,(R u121 Z2941 121),(R (R Z4557 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5377 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1253 57),(R Z7071 u16 16),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u48 Z2350 48),Z3331⟩,⟨⟨(R u1 Z405 1),(R (R Z5766 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z7414 u16 16) u31 31),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2704,Z3733⟩,⟨⟨(R u78 Z696 78),Z6238,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1744,(R Z7643 u31 31),Z1744,Z1744⟩,(R u117 (R u103 Z2848 103) 117),Z4240⟩,⟨⟨(R u68 Z1004 68),Z6622,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u103 Z2010 103),(R u60 (R u57 Z3000 57) 60),(R (R Z4586 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5422 u43 43),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1311,(R Z7191 u16 16),Z1311,Z1311⟩,(R u103 Z2441 103),Z3412⟩,⟨⟨(R u78 Z478 78),(R Z5806 u43 43),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1495,(R Z7447 u16 16),Z1495,Z1495⟩,(R u53 Z2736 53),Z3789⟩,⟨⟨(R u1 Z814 1),(R Z6342 u16 16),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z7684 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2901,Z4306⟩,⟨⟨(R u117 Z1069 117),Z6795,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u48 Z2045 48),(R u57 (R u53 Z3116 53) 57),Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5276 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R (R Z6937 u16 16) u31 31),Z1161,Z1161⟩,Z2233,Z3207⟩,⟨⟨(R u15 Z289 15),(R (R Z5545 u42 42) u106 106),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1364 u31 31),(R Z7293 u16 16),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2605,Z3539⟩,⟨⟨(R u15 Z614 15),Z6006,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z7488 u16 16) u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u53 Z2758 53),Z3866⟩,⟨⟨(R Z915 u86 86),Z6450,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1928,(R Z7747 u64 64),Z1928,Z1928⟩,(R u57 Z2928 57),Z4414⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5330 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1215,(R Z6991 u64 64),Z1215,Z1215⟩,Z2325,Z3259⟩,⟨⟨(R u68 Z371 68),(R (R Z5667 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1392,(R Z7361 u64 64),Z1392,Z1392⟩,Z2661,Z3616⟩,⟨⟨(R u78 Z684 78),Z6130,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1659,(R Z7577 u64 64),Z1659,Z1659⟩,(R u53 Z2817 53),(R (R Z3935 u42 42) u106 106)⟩,⟨⟨(R u4 Z973 4),Z6554,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R Z7850 u64 64),Z1968,Z1968⟩,(R u121 Z2945 121),(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5386 u43 43),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1271 121),(R Z7079 u16 16),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2382,Z3351⟩,⟨⟨(R u65 Z422 65),(R (R Z5777 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7428 u16 16),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2715,Z3741⟩,⟨⟨(R u78 Z700 78),(R Z6294 u16 16),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1763 u106 106),(R Z7651 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2881 u64 64),Z4252⟩,⟨⟨(R u68 Z1012 68),Z6666,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u103 Z2014 103),(R u57 Z3012 57),(R Z4604 u43 43)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5464 u42 42) u43 43) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,(R Z7199 u16 16),Z1325,Z1325⟩,(R u48 (R u44 Z2459 44) 48),Z3420⟩,⟨⟨Z529,(R Z5816 u43 43),Z529,Z529⟩,⟨Z1499,(R (R Z7455 u16 16) u31 31),Z1499,Z1499⟩,(R u117 Z2740 117),Z3823⟩,⟨⟨(R u65 Z843 65),Z6354,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z7691,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2905,Z4314⟩,⟨⟨(R u22 Z1087 22),Z6842,(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R u103 Z2066 103),(R u121 (R u117 Z3142 117) 121),Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5288,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,(R Z6944 u16 16),Z1169,Z1169⟩,(R Z2238 u108 108),(R Z3232 u64 64)⟩,⟨⟨(R Z328 u79 79),(R (R Z5550 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1374,(R Z7304 u16 16),Z1374,Z1374⟩,Z2609,Z3568⟩,⟨⟨(R u78 Z632 78),Z6030,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1597,(R Z7511 u64 64),Z1597,Z1597⟩,(R u53 (R u22 Z2762 22) 53),Z3875⟩,⟨⟨Z935,Z6470,Z935,Z935⟩,⟨Z1939,(R Z7767 u64 64),Z1939,Z1939⟩,(R u121 Z2933 121),Z4484⟩⟩,⟨⟨⟨Z88,Z5339,Z88,Z88⟩,⟨(R Z1231 u86 86),(R Z7015 u64 64),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2336,Z3292⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5753 u42 42) u43 43) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u60 Z1398 60),(R Z7394 u64 64),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u60 Z2668 60),Z3635⟩,⟨⟨(R u78 Z688 78),Z6162,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1694 65),(R Z7596 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2834 117),Z4198⟩,⟨⟨(R u4 Z982 4),(R Z6570 u31 31),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1974,(R u60 (R u57 Z2950 57) 60),(R (R Z4572 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5403,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1279 121),(R Z7117 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2395 u106 106) u112 112),Z3359⟩,⟨⟨(R u65 Z430 65),(R (R Z5782 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u31 31),(R Z7434 u16 16),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u53 Z2721 53),Z3762⟩,⟨⟨(R u78 Z704 78),(R Z6310 u16 16),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R (R Z1790 u36 36) u39 39) u43 43),(R Z7666 u64 64),(R (R (R Z1790 u36 36) u39 39) u43 43),(R (R (R Z1790 u36 36) u39 39) u43 43)⟩,Z2891,(R (R Z4274 u42 42) u106 106)⟩,⟨⟨Z1023,(R Z6710 u64 64),Z1023,Z1023⟩,(R u103 Z2024 103),(R u121 Z3038 121),Z4644⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5471 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1330,Z7227,Z1330,Z1330⟩,(R u57 (R u53 Z2518 53) 57),Z3441⟩,⟨⟨(R Z545 u79 79),Z5856,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1504 32),(R (R (R Z7460 u16 16) u31 31) u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2745 117),Z3829⟩,⟨⟨(R u65 Z854 65),Z6386,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),(R Z7701 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2909,Z4346⟩,⟨⟨(R u22 Z1098 22),(R Z6862 u64 64),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2083,Z3175,Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5234,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,(R Z6900 u64 64),Z1135,Z1135⟩,(R u121 Z2126 121),Z3183⟩,⟨⟨Z228,Z5502,Z228,Z228⟩,⟨Z1337,(R Z7247 u64 64),Z1337,Z1337⟩,Z2560,Z3527⟩,⟨⟨(R u68 Z586 68),Z5868,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1513 32),(R Z7475 u16 16),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u117 Z2751 117),Z3841⟩,⟨⟨Z888,Z6410,Z888,Z888⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7722 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2917 57),Z4374⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z6971,Z1179,Z1179⟩,Z2299,Z3243⟩,⟨⟨(R u4 Z346 4),Z5564,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1384,(R Z7334 u31 31),Z1384,Z1384⟩,Z2634,Z3591⟩,⟨⟨Z645,Z6094,Z645,Z645⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7521 u64 64),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u117 Z2784 117),Z3880⟩,⟨⟨Z961,(R Z6498 u31 31),Z961,Z961⟩,⟨Z1952,(R (R Z7796 u31 31) u64 64),Z1952,Z1952⟩,(R u121 Z2938 121),Z4512⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5373 u42 42) u43 43) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1239 57),(R Z7036 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2346,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R Z5762 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1422,(R Z7408 u16 16),Z1422,Z1422⟩,Z2693,Z3651⟩,⟨⟨(R u78 Z693 78),Z6218,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1718,Z7640,Z1718,Z1718⟩,(R u117 Z2845 117),Z4230⟩,⟨⟨(R u4 Z990 4),Z6606,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u103 Z2007 103),(R u121 Z2979 121),(R (R Z4583 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5414,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1302,(R Z7173 u16 16),Z1302,Z1302⟩,(R u15 Z2417 15),Z3382⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5794 u43 43),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1484,(R (R Z7443 u16 16) u64 64),Z1484,Z1484⟩,(R u53 Z2729 53),Z3783⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u31 31),(R Z6334 u16 16),(R (R (R u15 Z728 15) u16 16) u31 31),(R (R (R u15 Z728 15) u16 16) u31 31)⟩,⟨Z1805,(R Z7677 u64 64),Z1805,Z1805⟩,Z2898,Z4296⟩,⟨⟨(R u117 Z1064 117),(R Z6789 u16 16),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u103 Z2029 103),(R u60 (R u44 Z3072 44) 60),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5271 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1157,(R Z6934 u16 16),Z1157,Z1157⟩,Z2228,Z3200⟩,⟨⟨(R u78 Z269 78),(R Z5523 u43 43),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1341,(R Z7282 u64 64),Z1341,Z1341⟩,Z2600,Z3534⟩,⟨⟨(R u15 Z611 15),Z5990,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1533,(R (R Z7485 u16 16) u64 64),Z1533,Z1533⟩,(R u53 Z2755 53),Z3860⟩,⟨⟨(R Z911 u86 86),Z6426,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1917 117),(R Z7732 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2922 57),Z4398⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5318 u43 43),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1186 22),(R Z6981 u64 64),(R u22 Z1186 22),(R u22 Z1186 22)⟩,Z2320,Z3247⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5663 u42 42) u43 43) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1389,Z7349,Z1389,Z1389⟩,Z2649,Z3613⟩,⟨⟨(R u78 Z681 78),Z6114,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z7538 u31 31) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,(R u53 Z2807 53),Z3884⟩,⟨⟨Z968,(R Z6530 u64 64),Z968,Z968⟩,⟨Z1963,(R Z7839 u64 64),Z1963,Z1963⟩,(R u121 Z2942 121),(R (R Z4558 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u36 36),(R (R Z5378 u42 42) u106 106),(R (R (R u4 Z158 4) u12 12) u36 36),(R (R (R u4 Z158 4) u12 12) u36 36)⟩,⟨(R u121 Z1265 121),(R Z7072 u16 16),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u48 Z2351 48),Z3337⟩,⟨⟨(R u65 Z415 65),(R (R Z5767 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7420 u16 16),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2705,Z3735⟩,⟨⟨(R u78 Z697 78),(R Z6258 u31 31),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1760 u106 106),Z7646,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2859,Z4248⟩,⟨⟨(R u68 Z1006 68),(R Z6626 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u103 Z2011 103),(R u60 (R u57 Z3001 57) 60),(R (R Z4587 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5430,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1316,(R Z7192 u16 16),Z1316,Z1316⟩,(R u103 Z2444 103),Z3413⟩,⟨⟨(R Z490 u106 106),(R Z5809 u43 43),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1496,(R Z7449 u16 16),Z1496,Z1496⟩,(R u117 Z2737 117),Z3801⟩,⟨⟨(R u1 Z817 1),(R (R Z6346 u16 16) u64 64),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),(R Z7686 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2902,Z4308⟩,⟨⟨(R Z1070 u86 86),(R Z6805 u64 64),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R Z2053 u36 36) u39 39),(R u57 (R u53 Z3122 53) 57),Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5277 u43 43),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,(R Z6940 u16 16),Z1163,Z1163⟩,Z2235,Z3208⟩,⟨⟨(R Z304 u39 39),(R (R Z5546 u42 42) u106 106),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1368,(R Z7296 u16 16),Z1368,Z1368⟩,Z2606,Z3540⟩,⟨⟨(R u15 Z615 15),Z6014,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1590,Z7502,Z1590,Z1590⟩,(R u53 Z2759 53),Z3868⟩,⟨⟨(R Z916 u86 86),Z6454,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1933,(R Z7753 u64 64),Z1933,Z1933⟩,(R u57 Z2929 57),Z4418⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5331 u43 43),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1218,(R Z6992 u31 31),Z1218,Z1218⟩,Z2328,Z3260⟩,⟨⟨(R u68 Z372 68),(R (R Z5668 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1393,(R (R Z7369 u31 31) u64 64),Z1393,Z1393⟩,Z2662,Z3617⟩,⟨⟨(R u78 Z685 78),Z6138,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),(R Z7579 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2819 53),Z4190⟩,⟨⟨(R u4 Z976 4),Z6562,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z7851 u64 64),Z1971,Z1971⟩,Z2946,(R (R Z4567 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5388 u43 43),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1274 121),(R (R Z7081 u16 16) u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u78 Z2383 78),Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z5778 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z7430 u16 16),Z1447,Z1447⟩,(R Z2716 u124 124),Z3758⟩,⟨⟨(R u78 Z701 78),(R Z6298 u16 16),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1764 u106 106),(R Z7654 u31 31),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2883 u64 64),Z4254⟩,⟨⟨(R u68 Z1013 68),(R Z6670 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u103 Z2018 103),(R u57 Z3014 57),(R Z4616 u43 43)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5465 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1327,(R Z7200 u16 16),Z1327,Z1327⟩,(R u48 (R u44 Z2465 44) 48),Z3422⟩,⟨⟨(R Z540 u79 79),Z5834,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1500,(R (R Z7457 u16 16) u31 31),Z1500,Z1500⟩,(R u117 Z2741 117),Z3826⟩,⟨⟨(R u65 Z845 65),Z6358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z7693,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2906,Z4322⟩,⟨⟨(R u22 Z1088 22),Z6846,(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2068,(R u121 (R u117 Z3148 117) 121),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5302,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R (R Z6945 u16 16) u64 64),Z1172,Z1172⟩,(R Z2239 u108 108),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z334,(R Z5551 u43 43),Z334,Z334⟩,⟨Z1375,(R (R Z7306 u16 16) u64 64),Z1375,Z1375⟩,Z2610,Z3574⟩,⟨⟨(R u78 Z633 78),(R Z6042 u16 16),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7512,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 (R u22 Z2763 22) 53),Z3876⟩,⟨⟨Z940,Z6478,Z940,Z940⟩,⟨Z1942,(R Z7768 u64 64),Z1942,Z1942⟩,(R u121 Z2934 121),Z4494⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5353 u42 42) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z7021 u64 64),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,Z2339,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5755 u42 42) u43 43) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z7396 u64 64),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,(R u60 Z2671 60),Z3637⟩,⟨⟨(R u78 Z689 78),(R Z6166 u64 64),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1700 65),Z7633,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u4 Z984 4),(R Z6594 u31 31),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1975,(R u57 Z2951 57),(R (R Z4574 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5404,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1280 121),Z7122,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2401,Z3373⟩,⟨⟨(R u65 Z431 65),(R (R Z5784 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u31 31),(R (R Z7435 u16 16) u31 31),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u53 Z2724 53),Z3763⟩,⟨⟨(R u15 Z716 15),(R (R Z6314 u16 16) u31 31),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1796 103),Z7669,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2893,(R (R Z4275 u42 42) u106 106)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R Z6781 u16 16),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,(R u103 Z2025 103),(R u121 Z3039 121),Z4646⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5472 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1331,(R Z7229 u31 31),Z1331,Z1331⟩,(R u121 (R u117 Z2538 117) 121),Z3465⟩,⟨⟨(R u68 Z574 68),Z5859,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u22 Z1505 22),(R Z7465 u16 16),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u117 Z2747 117),Z3830⟩,⟨⟨Z859,Z6394,Z859,Z859⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7703 u31 31),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,Z2910,Z4354⟩,⟨⟨(R u22 Z1099 22),(R Z6873 u64 64),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u57 Z2102 57),(R Z3179 u64 64),Z5207⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23851 ok23851)
