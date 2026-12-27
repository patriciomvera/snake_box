import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27353 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026919680013271092) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 1008926169741606966) (lf 1400995) (lf 1400995)) (node (lf 14698569875) (lf 15235055652) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 14899478560) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403029131) (lf 1117010364258517078) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 9150666026733141884986) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 16846028880) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 14899675192) (lf 2056315) (lf 2056315))) (node (node (lf 963853893275631750) (lf 981879282806997036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998013082) (lf 9298276025712291807322) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714698912) (lf 7674701296663068655630) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244337)) (node (node (lf 1319057) (lf 8412553066105004310580) (lf 1319057) (lf 1319057)) (node (lf 5973352521) (lf 1022405086275698708) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579047833768) (lf 7674701301061115166742) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375461))) (node (node (node (lf 1335435) (lf 119855693643830) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1135032458745249846) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 972874283179769904) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 107763145932836) (lf 2007219) (lf 2007219))) (node (node (lf 5301739535) (lf 1117015861950873696) (lf 5301739535) (lf 5301739535)) (node (lf 11363464596172608782356) (lf 1080989262411497550) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321755) (lf 16846225512) (lf 6510321755) (lf 6510321755)) (node (lf 139105000063196) (lf 14496235580) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14563877015) (lf 1026915279751987244) (lf 14563877015) (lf 14563877015)) (node (lf 12819243169) (lf 9298194966416557129828) (lf 12819243169) (lf 12819243169)) (node (lf 13134568224772871192612) (lf 82473304375316) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359035)) (node (node (lf 55528894341157) (lf 9298122882434240004148) (lf 55528894341157) (lf 55528894341157)) (node (lf 745547) (lf 1022407285433204758) (lf 745547) (lf 745547)) (node (lf 1941675) (lf 118757322850326) (lf 1941675) (lf 1941675)) (lf 3457387))) (node (node (node (lf 188423) (lf 963872583764852794) (lf 188423) (lf 188423)) (node (lf 16040468623) (lf 1116994970222968890) (lf 16040468623) (lf 16040468623)) (node (lf 135804653068439) (lf 124809065988156) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 7969885243834116915238) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 139653278654564) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 8412724221582542372950) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202833862875) (lf 8117540246923703418892) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 981886983751221386) (lf 1144034163662995500) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161633475) (lf 1144052860461219960) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 855765297222090772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125)) (node (node (lf 10846928731713944436742) (lf 9298185932829023305780) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12322920481182758551622) (lf 1022421579353014298) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 893029) (lf 104463939911706) (lf 893029) (lf 893029)) (lf 3424633))) (node (node (node (lf 1187973) (lf 117656804573262) (lf 1187973) (lf 1187973)) (node (lf 11879686289) (lf 9298140900131284402234) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 1044959921273897028) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295513) (lf 999920075367219248) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 139654620831864) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1144052858179518550) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098144) (lf 7674539167076483022862) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326231) (lf 14899871824) (lf 3326231) (lf 3326231))) (node (node (lf 120957017686156) (lf 1144052855360946220) (lf 120957017686156) (lf 120957017686156)) (node (lf 127007083520195) (lf 15234859020) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 7231817313704694988822) (lf 136904835916005) (lf 136904835916005)) (lf 3539287)) (node (node (lf 11342766245) (lf 1135009369000722486) (lf 11342766245) (lf 11342766245)) (node (lf 131956429430984) (lf 1022438072430329888) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194343) (lf 936836688792485920) (lf 16175194343) (lf 16175194343)) (lf 810742499986800684)))) (node (node (node (node (lf 286739) (lf 1116991671687872519) (lf 286739) (lf 286739)) (node (lf 12550758539) (lf 1117012562409111606) (lf 12550758539) (lf 12550758539)) (node (lf 5973368853) (lf 124805710315558) (lf 5973368853) (lf 5973368853)) (node (lf 8892402629997261095088) (lf 999895885305741348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 139652338728967) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 1144050657277182010) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191309338) (lf 14496325720) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072827) (lf 122058541875260) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 1080958476085542956) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 9150612004428334268512) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 107761669537806) (lf 827491) (lf 827491)) (lf 3473717)) (node (node (lf 15100813457) (lf 1144016572013559860) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 124804502355988) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 7969876227838769135638) (lf 892971) (lf 892971)) (lf 3506533))) (node (node (node (lf 1597603) (lf 126452897726518) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 1135033558256894006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12618104419557713690646) (lf 15235153968) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023603) (lf 14899511332) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 139653009899527) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 1135039055815114830) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369947) (lf 87970325725196) (lf 8389369947) (lf 8389369947)) (node (lf 1148555360443547838) (lf 15570108476) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416458905) (lf 8265105209906579554348) (lf 12416458905) (lf 12416458905)) (node (lf 12752191648) (lf 1144046262049177700) (lf 12752191648) (lf 12752191648)) (node (lf 128108474179749) (lf 87970862596116) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)) (node (node (lf 88255274414894044227608580) (lf 8855419039062914973748) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436432397) (lf 1022425977131155478) (lf 5436432397) (lf 5436432397)) (node (lf 1958059) (lf 127553416003606) (lf 1958059) (lf 1958059)) (lf 3408241))) (node (node (node (lf 1237127) (lf 1008908580172857402) (lf 1237127) (lf 1237127)) (node (lf 16040386703) (lf 8265105217603160948794) (lf 16040386703) (lf 16040386703)) (node (lf 9076770979996205891734) (lf 811068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 118758396592166) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 139653412855910) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 9298167937122211463254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123160269373654) (lf 127552744914956) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260685) (lf 118760409858116) (lf 3260685) (lf 3260685))) (node (node (lf 10403094669) (lf 9150593961442522431532) (lf 10403094669) (lf 10403094669)) (node (lf 125907571876035) (lf 1022405085738827788) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 8560145015501272629268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490127)) (node (node (lf 1035920284480454790) (lf 1144040761269731380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6510223439) (lf 1044959918455324698) (lf 6510223439) (lf 6510223439)) (node (lf 892973) (lf 118757591285786) (lf 892973) (lf 892973)) (lf 3187075))) (node (node (node (lf 1253521) (lf 136348368306254) (lf 1253521) (lf 1253521)) (node (lf 1974449) (lf 8855446063959214129210) (lf 1974449) (lf 1974449)) (node (lf 136904298930391) (lf 1022435875957178438) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693419988264353848) (lf 855785088431390776) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161207443) (lf 139654889267324) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424494424216) (lf 9298167939321234718810) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025212113) (lf 7010483402019495477262) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424547) (lf 127557845188696) (lf 3424547) (lf 3424547))) (node (node (lf 2214780943) (lf 981883680853508148) (lf 2214780943) (lf 2214780943)) (node (lf 1035937878814244998) (lf 1022401787338113038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835915977) (lf 7010483406417541988374) (lf 136904835915977) (lf 136904835915977)) (lf 3391835)) (node (node (lf 11879653541) (lf 123151745400886) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898621072) (lf 15235022880) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958119) (lf 999903581618815008) (lf 1958119) (lf 1958119)) (lf 963864884028997639)))) (node (node (node (node (lf 1204357) (lf 139650056749063) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1035951066443415606) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973254165) (lf 1022435873809694758) (lf 5973254165) (lf 5973254165)) (node (lf 974931) (lf 8560118002699601379364) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 1117012563281772634) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 139652338729038) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610245066907) (lf 1044959922884509788) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 122058944577596) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 7896044227642150830124) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1144040764222521440) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 114358739402766) (lf 1892579) (lf 1892579)) (lf 3424567)) (node (node (lf 3422871587) (lf 1116991671688085556) (lf 3422871587) (lf 3422871587)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 8117459187627968741398) (lf 811083) (lf 811083)) (lf 3424615))) (node (node (node (lf 303109) (lf 131950455947318) (lf 303109) (lf 303109)) (node (lf 1062946280693858444) (lf 1135043453861691446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311441748119) (lf 1022435875017654328) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 96768163708966) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1080989262411497479) (lf 2214731789) (lf 2214731789)) (node (lf 828761849185206420) (lf 139654889177166) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389402717) (lf 999895883695128588) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 8117504245614475083838) (lf 3195139) (lf 3195139))) (node (node (lf 3959644179) (lf 9150548925446248644652) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 9150666050922397696102) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 90169885884436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 125905692598437) (lf 8412724202890844700724) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241689613) (lf 1022438071759241238) (lf 6241689613) (lf 6241689613)) (node (lf 1663147) (lf 999887088541499418) (lf 1663147) (lf 1663147)) (lf 3359091))) (node (node (node (lf 335889) (lf 1080966174210916410) (lf 335889) (lf 335889)) (node (lf 1071961176731369614) (lf 9150548933142830039098) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510288983) (lf 1022424880303865918) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 101166881374256) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850316) (lf 1135039056553410672) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 9150611998930776129622) (lf 1515577) (lf 1515577)) (node (lf 139652943790294) (lf 7231799294908138962958) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227925) (lf 114362497499206) (lf 3227925) (lf 3227925))) (node (node (lf 14832378005) (lf 9150611975841031946284) (lf 14832378005) (lf 14832378005)) (node (lf 125357748953220) (lf 124803965485068) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642343) (lf 999913476418306068) (lf 66528037642343) (lf 66528037642343)) (lf 3424597)) (node (node (lf 3825541159) (lf 1144050656874528820) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412305) (lf 1022413883174158368) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484325) (lf 7231862355198526914592) (lf 16980484325) (lf 16980484325)) (lf 3416479))) (node (node (node (lf 1646745) (lf 17046757454) (lf 1646745) (lf 1646745)) (node (lf 16174686381) (lf 8486529196882861523002) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930377) (lf 15235334214) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641107641) (lf 8117450199120411656248) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1144039664308224090) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025113761) (lf 999887087736193038) (lf 123710025113761) (lf 123710025113761)) (lf 3162407)) (node (node (lf 4228079639) (lf 1080962874132054068) (lf 4228079639) (lf 4228079639)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 87970996813846) (lf 136904835899593) (lf 136904835899593)) (lf 3539291)) (node (node (lf 15637815465) (lf 17046290486) (lf 15637815465) (lf 15637815465)) (node (lf 745555) (lf 1022413883442593828) (lf 745555) (lf 745555)) (node (lf 62129454063665) (lf 8117459193125526880288) (lf 62129454063665) (lf 62129454063665)) (lf 139649519812613)))) (node (node (node (node (lf 1204359) (lf 8926117942) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 139653009899574) (lf 33538393350157) (lf 33538393350157)) (node (lf 1531274456344330260) (lf 16845684774) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2023669) (lf 11006345252) (lf 2023669) (lf 2023669))) (node (node (lf 11610988683) (lf 139652607565914) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286613) (lf 139652607197262) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 1859806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711436585126035516) (lf 972891874627551292) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 5973155865) (lf 8855274919476792344620) (lf 5973155865) (lf 5973155865)) (node (lf 2089151) (lf 9298276029010826690656) (lf 2089151) (lf 2089151)) (node (lf 59930430971941) (lf 120955809267726) (lf 59930430971941) (lf 59930430971941)) (lf 3211577)) (node (node (lf 12013854883) (lf 8412679166894570913844) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 15234924564) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 8117504223624242528278) (lf 1958125) (lf 1958125)) (lf 3178857))) (node (node (node (lf 1351813) (lf 17046741046) (lf 1351813) (lf 1351813)) (node (lf 11879637135) (lf 981886979388588090) (lf 11879637135) (lf 11879637135)) (node (lf 119311441649815) (lf 16845832248) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 990883183661121574) (lf 16980582645) (lf 16980582645))) (node (node (lf 5436088337) (lf 1135032459349426276) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 8855419057754612645974) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353243) (lf 9395732492) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 999920076306743358) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 8412697176895033917484) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 1144052859253260390) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 7231952420594004721684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437)) (node (node (lf 8412526037914533249156) (lf 1144037462734798900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285802479628) (lf 15234940950) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8389533805) (lf 96767358402586) (lf 8389533805) (lf 8389533805)) (lf 3506547))) (node (node (node (lf 1187975) (lf 1135009369739460666) (lf 1187975) (lf 1187975)) (node (lf 1369121227708629008) (lf 8412697184591615311930) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 66526426882073) (lf 15235268670) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783975) (lf 107763951239216) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570207763) (lf 139654083960944) (lf 5570207763) (lf 5570207763)) (node (lf 11511025036863824265240) (lf 9298239994716249522262) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555735073) (lf 999881590177972238) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162391) (lf 127556637229126) (lf 3162391) (lf 3162391))) (node (node (lf 990879889287708812) (lf 9150666019036560490540) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 56630687948871) (lf 1022431474018287628) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 120956211920916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408215)) (node (node (lf 7046766629) (lf 981886979388424246) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192777) (lf 1022424878290599968) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 91270202834976) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 1006739467) (lf 1026938371845161046) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1144039662160740410) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570648) (lf 124809469624400) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521802424) (lf 8117540271112959230008) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 810731505810817156) (lf 1144013272941756460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 1144040763819868250) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 96766553096206) (lf 123709622460577) (lf 123709622460577)) (lf 3440941)) (node (node (lf 6509830169) (lf 837768491972378676) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 96767089967126) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993)) (node (node (lf 3959775267) (lf 1080981565829988406) (lf 3959775267) (lf 3959775267)) (node (lf 14698602707) (lf 1130511269615927332) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488242360368) (lf 999913477223612448) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 837768495663366196))))) (node (node (node (node (node (lf 155655) (lf 1026919677798285319) (lf 155655) (lf 155655)) (node (lf 1532075) (lf 1026940568519524406) (lf 1532075) (lf 1532075)) (node (lf 981902380672499858) (lf 16845668388) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132506789224625) (lf 127554087092256) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624254603) (lf 1135024762902249558) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 9298239979323086733370) (lf 12148170915) (lf 12148170915)) (node (lf 51133398278171) (lf 1022438076188426328) (lf 51133398278171) (lf 51133398278171)) (node (lf 1024123) (lf 127555697705016) (lf 1024123) (lf 1024123))) (node (node (lf 117657945956486) (lf 1008900880973873196) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126002723126591642) (lf 1144050659424665690) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976446263456) (lf 999903580410855438) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309873)) (node (node (lf 15100813457) (lf 8855274923874838855732) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 1022407285298987028) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052578913616040) (lf 999903580947726358) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391845))) (node (node (node (lf 1597579) (lf 119852807667719) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 139653278367798) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419557713788998) (lf 1022435874480783408) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056439) (lf 999913477492047908) (lf 2056439) (lf 2056439))) (node (node (lf 9961593089371192508422) (lf 1135030260326170720) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363464594523139899412) (lf 1117018059967332430) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510321755) (lf 78074720927756) (lf 6510321755) (lf 6510321755)) (node (lf 140203773386943) (lf 122060555386940) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805780629) (lf 1116987273641574444) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 1144040764490956900) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132933) (lf 84672327663636) (lf 130307766132933) (lf 130307766132933)) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 1144031965176578100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 1022408384944848918) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 999920073622388758) (lf 1958115) (lf 1958115)) (lf 3506539))) (node (node (node (lf 319495) (lf 963872583899070522) (lf 319495) (lf 319495)) (node (lf 12819193999) (lf 1135009369000886330) (lf 12819193999) (lf 12819193999)) (node (lf 9076798002144061571270) (lf 120952923586620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 108862791794726) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940559) (lf 1080990363466727526) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680295) (lf 8486511197877514797142) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202833862871) (lf 999920072951300108) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178765) (lf 8117504248913009967172) (lf 3178765) (lf 3178765))) (node (node (lf 10805797013) (lf 8412724198492798189612) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 1022395190134030348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 122055723286548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408207)) (node (node (lf 10847144904496058220550) (lf 1144039661758087220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12322920481182758551566) (lf 1022431474957811738) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693613) (lf 108861986488346) (lf 7315693613) (lf 7315693613)) (lf 3449251))) (node (node (node (lf 1253509) (lf 123154362794062) (lf 1253509) (lf 1253509)) (node (lf 16174686381) (lf 1144034164602519610) (lf 16174686381) (lf 16174686381)) (node (lf 8120901657) (lf 15235317828) (lf 8120901657) (lf 8120901657)) (node (lf 66527500640313) (lf 120958090969136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 139654889177093) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 8412724223781565628506) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401323032608) (lf 8117261024846317568014) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178785) (lf 127557308317776) (lf 3178785) (lf 3178785))) (node (node (lf 2214813719) (lf 837768490630168628) (lf 2214813719) (lf 2214813719)) (node (lf 127008023060679) (lf 16845471756) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 7674539171474529533974) (lf 128108608659657) (lf 128108608659657)) (lf 3277145)) (node (node (lf 11879653543) (lf 139650459451446) (lf 11879653543) (lf 11879653543)) (node (lf 123159329702032) (lf 124809469231136) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114734831) (lf 990879885126238240) (lf 17114734831) (lf 17114734831)) (lf 837764097616855084)))) (node (node (node (node (lf 548899) (lf 1135006071204577332) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 1135026961187029046) (lf 1417261) (lf 1417261)) (node (lf 6241804357) (lf 1022424878693253158) (lf 6241804357) (lf 6241804357)) (node (lf 1085498367919390896) (lf 8560081973902582349860) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476885643) (lf 139652339130454) (lf 11476885643) (lf 11476885643)) (node (lf 837768498751226002) (lf 1144052856300470330) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584816600607743361050) (lf 15235481688) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 1044939574134423612) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 1116987273641377836) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860077) (lf 1144039664710877280) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 108861181181966) (lf 843875) (lf 843875)) (lf 3522869)) (node (node (lf 1335331) (lf 963869282075787316) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1022421578950361108) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 8117450180428713984022) (lf 909411) (lf 909411)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 131948911968261) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1117024657037197366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 16845766704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 127554355527716) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 139653010219104) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 139654083772494) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369947) (lf 7674584201973245181964) (lf 8389369947) (lf 8389369947)) (node (lf 1148555359906676926) (lf 107764890763326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14563942553) (lf 8412679162496524402732) (lf 14563942553) (lf 14563942553)) (node (lf 12752126112) (lf 9298276031209849946212) (lf 12752126112) (lf 12752126112)) (node (lf 134705543946405) (lf 7010501419716539875348) (lf 134705543946405) (lf 134705543946405)) (lf 3522875)) (node (node (lf 99517413499043) (lf 9150566944242804670516) (lf 99517413499043) (lf 99517413499043)) (node (lf 6241787973) (lf 1022431474689376278) (lf 6241787973) (lf 6241787973)) (node (lf 1859787) (lf 7010483408616565243930) (lf 1859787) (lf 1859787)) (lf 3441009))) (node (node (node (lf 1368199) (lf 1026922978548154426) (lf 1368199) (lf 1368199)) (node (lf 855780697633505422) (lf 8412679170193105797178) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 9076798002144061472918) (lf 1859644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 14899527718) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 139653412872294) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 1144037465016500310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1144037465621479638) (lf 81373390077966) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162383) (lf 120959433146436) (lf 3162383) (lf 3162383))) (node (node (lf 14832328853) (lf 9298167914032467279916) (lf 14832328853) (lf 14832328853)) (node (lf 109964384813188) (lf 1022407284762116108) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 104463537258516) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 1384489) (lf 9150666023434607001652) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 15234973722) (lf 7583965263) (lf 7583965263)) (node (lf 16175177957) (lf 120956614574106) (lf 16175177957) (lf 16175177957)) (lf 3219847))) (node (node (node (lf 1384593) (lf 136348502523982) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 9150593969139103825978) (lf 11879686313) (lf 11879686313)) (node (lf 123709622509721) (lf 1022438074980466758) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 12348522552) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 810742494550982700) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1144037465284935770) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 7231844330904412749838) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457315) (lf 14899970140) (lf 3457315) (lf 3457315))) (node (node (lf 4228128791) (lf 1008905279020384308) (lf 4228128791) (lf 4228128791)) (node (lf 8486466154191170060422) (lf 1022405085873045518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 7231844335302459260950) (lf 136904835915945) (lf 136904835915945)) (lf 3440987)) (node (node (lf 12416524453) (lf 125351037091894) (lf 12416524453) (lf 12416524453)) (node (lf 1080987069898621072) (lf 10738425888) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2089199) (lf 104464342564896) (lf 2089199) (lf 2089199)) (lf 963864887317676076)))) (node (node (node (node (lf 1335429) (lf 139650057429044) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 1080987063388209206) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241689621) (lf 1022438072832983078) (lf 6241689621) (lf 6241689621)) (node (lf 811091) (lf 101166076067876) (lf 811091) (lf 811091))) (node (node (lf 3020038157) (lf 139652607197189) (lf 3020038157) (lf 3020038157)) (node (lf 33538661834773) (lf 1008926169741606990) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610245001371) (lf 14764761180) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711436586065690716) (lf 13153894460) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5972893717) (lf 8043618180232095678508) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 9150666047623862812768) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 8117540248023215046670) (lf 1859779) (lf 1859779)) (lf 3473719)) (node (node (lf 87650737709102135901454371) (lf 139650056962100) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012101) (lf 1022438071625023508) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 999907978994302998) (lf 811051) (lf 811051)) (lf 3457383))) (node (node (node (lf 565253) (lf 136348368306230) (lf 565253) (lf 565253)) (node (lf 12819243179) (lf 139654620708918) (lf 12819243179) (lf 12819243179)) (node (lf 122610110881991) (lf 1044959920468590648) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 8560118003799113007142) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1080989263955099748) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319140) (lf 8265123247394833252438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1024093) (lf 96766418878476) (lf 1024093) (lf 1024093)) (node (lf 3416479) (lf 999913479236878398) (lf 3416479) (lf 3416479))) (node (node (lf 3959644171) (lf 9298122878036193493036) (lf 3959644171) (lf 3959644171)) (node (lf 4765294659) (lf 9298240003512342544486) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 91269397528596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 125906229502117) (lf 8855446060660679245876) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124504285802479684) (lf 124809469149206) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 9224444023323630321834) (lf 87971265249306) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391859))) (node (node (node (lf 598033) (lf 1116994971095728186) (lf 598033) (lf 598033)) (node (lf 1071961176731336846) (lf 9298122885732774887482) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8120901719) (lf 972881979761164350) (lf 8120901719) (lf 8120901719)) (node (lf 17114800375) (lf 122057602334768) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 139654083772421) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 9298185951520720978006) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 7305586271203111387150) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 118760544075846) (lf 3277077) (lf 3277077))) (node (node (lf 14832377997) (lf 9298185928430976794668) (lf 14832377997) (lf 14832377997)) (node (lf 1630279) (lf 1022421578413490188) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 114359142055956) (lf 66528037642341) (lf 66528037642341)) (lf 3473749)) (node (node (lf 7046766631) (lf 1144052855897817140) (lf 7046766631) (lf 7046766631)) (node (lf 7583965257) (lf 1022418281220735008) (lf 7583965257) (lf 7583965257)) (node (lf 15906676909) (lf 999889287967440928) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 1646761) (lf 981902375437156438) (lf 1646761) (lf 1646761)) (node (lf 132503030833297) (lf 8855464078357723643962) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930329) (lf 16845946950) (lf 136904298930329) (lf 136904298930329)) (node (lf 136904835801273) (lf 108863999754296) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182836929063844724740) (lf 8264952087519248678956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 8855473103149164445786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961617) (lf 87970459942926) (lf 123709890961617) (lf 123709890961617)) (lf 3260711)) (node (node (lf 4228079631) (lf 1116991671687888948) (lf 4228079631) (lf 4228079631)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 7231862349700968775702) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 15637881001) (lf 981902372551442486) (lf 15637881001) (lf 15637881001)) (node (lf 680003) (lf 1022418281489170468) (lf 680003) (lf 680003)) (node (lf 13577312605488510992464) (lf 108862389141536) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 139649520541740)))) (node (node (node (node (lf 1335431) (lf 9060335670) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 1035953265466703926) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531274456746983444) (lf 124806381404208) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 2056437) (lf 7231979450987862016036) (lf 2056437) (lf 2056437))) (node (node (lf 11611021453) (lf 1026943869403299936) (lf 11611021453) (lf 11611021453)) (node (lf 31339638464533) (lf 1117015860944044110) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 2056414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 122059749982268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893333) (lf 9150422824656682041388) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 1144050659827318880) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 14899331086) (lf 57731139018789) (lf 57731139018789)) (lf 3227961)) (node (node (lf 8338730055520019054755) (lf 8486466143189543338036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560262142083443769540) (lf 16845537300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 999913476552523798) (lf 1941731) (lf 1941731)) (lf 3309929))) (node (node (node (lf 1613957) (lf 17046757430) (lf 1613957) (lf 1613957)) (node (lf 16040468647) (lf 1008908577555464250) (lf 16040468647) (lf 16040468647)) (node (lf 135804250415255) (lf 124807723647036) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 11140562982) (lf 16712114405) (lf 16712114405))) (node (node (lf 5436219409) (lf 1135032459483644004) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296204436) (lf 9150566962934502342742) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980386013) (lf 104463000387596) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 120959030493246) (lf 3211529) (lf 3211529))) (node (node (lf 12550627467) (lf 8855419034664868462636) (lf 12550627467) (lf 12550627467)) (node (lf 14161584323) (lf 9298276037806919712880) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 7969822183543728963604) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391821)) (node (node (lf 8412526040113556504708) (lf 8486529193584326639668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285399777292) (lf 16845553686) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 925805) (lf 101165404979226) (lf 925805) (lf 925805)) (lf 3252619))) (node (node (node (lf 1253511) (lf 139650460065850) (lf 1253511) (lf 1253511)) (node (lf 1369155862660448272) (lf 8486484160886587736122) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6510288969) (lf 16845881406) (lf 6510288969) (lf 6510288969)) (node (lf 17114783959) (lf 108863462883376) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812127763) (lf 1135043454465704056) (lf 1812127763) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 1144046261109653590) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287299617) (lf 82472901722126) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 8117540284307098763344) (lf 3211543) (lf 3211543))) (node (node (lf 120957017735316) (lf 1144046258291081260) (lf 120957017735316) (lf 120957017735316)) (node (lf 98530627489893313900199942) (lf 1022435872064864268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 14899380244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424599)) (node (node (lf 3825606697) (lf 1008908577555300406) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461298454544) (lf 1022425977802244128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 96767761055776) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 1812045835) (lf 1035945568885194759) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 9150620990736868098106) (lf 3691421747) (lf 3691421747)) (node (lf 1117012018962432152) (lf 1044959922079203408) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9187586568371679461560) (lf 118759604551736) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838921751) (lf 837764092583657516) (lf 5838921751) (lf 5838921751)) (node (lf 105015911211163) (lf 9150666044325327929434) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714764496) (lf 101164599672846) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457325)) (node (node (lf 1297089471455625232) (lf 7896044232040197341236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416069) (lf 15234875406) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063144) (lf 101165136543766) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473761)) (node (node (lf 1417387) (lf 1117010363385823286) (lf 1417387) (lf 1417387)) (node (lf 14430134467) (lf 1022425978070679588) (lf 14430134467) (lf 14430134467)) (node (lf 13577312604388730732592) (lf 114359947362336) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 98965106835508))))) (node (node (node (node (node (lf 155659) (lf 1026919680147488820) (lf 155659) (lf 155659)) (node (lf 1400971) (lf 1035947767908483126) (lf 1400971) (lf 1400971)) (node (lf 6241853523) (lf 1022413883576811558) (lf 6241853523) (lf 6241853523)) (node (lf 1085498367919587536) (lf 91270471270436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403045515) (lf 139652338728965) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 1144046259230605370) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388745191374922) (lf 124809469689944) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007707) (lf 936853181466918972) (lf 1007707) (lf 1007707))) (node (node (lf 117657878806662) (lf 1026915279751790636) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227823600260169882) (lf 1144052858447954010) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013430876934635680) (lf 104463134605326) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375413)) (node (node (lf 1843361) (lf 9150422829054728552500) (lf 1843361) (lf 1843361)) (node (lf 7047159881) (lf 1022413882368851988) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 104463671476246) (lf 893027) (lf 893027)) (lf 3424613))) (node (node (node (lf 1335443) (lf 123154362794038) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1080990361923141686) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419557713788950) (lf 1022438073504071728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 118758262374436) (lf 2023651) (lf 2023651))) (node (node (lf 79174434898054) (lf 139653009899525) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740197) (lf 139653278367822) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057755) (lf 81373255860236) (lf 68725987057755) (lf 68725987057755)) (node (lf 1148555360443678942) (lf 14764703804) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393365) (lf 139649520091180) (lf 12416393365) (lf 12416393365)) (node (lf 104465954111648) (lf 9150666049822886068324) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132901) (lf 7969714097152671875092) (lf 130307766132901) (lf 130307766132901)) (lf 3440955)) (node (node (lf 88255274414891845003001860) (lf 8265123228703135580212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 1022418280549646358) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 120956346138646) (lf 2056431) (lf 2056431)) (lf 3285391))) (node (node (node (lf 581639) (lf 981886982274367546) (lf 581639) (lf 581639)) (node (lf 12819161231) (lf 139650459615290) (lf 12819161231) (lf 12819161231)) (node (lf 8191327264458147414166) (lf 124809334456380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 999913477626265638) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1117019160351539302) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680279) (lf 8855446079352376918102) (lf 34638307680279) (lf 34638307680279)) (node (lf 140202699612375) (lf 120955675049996) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 114362363281476) (lf 3195149) (lf 3195149))) (node (node (lf 10805797005) (lf 8486511174787770613804) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 9932603412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440975)) (node (node (lf 88859811120682653817520134) (lf 8855473082258443518004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920480632667160590) (lf 1022435873004388378) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1024109) (lf 999913476820959258) (lf 1024109) (lf 1024109)) (lf 3473785))) (node (node (node (lf 1384581) (lf 126452897726542) (lf 1384581) (lf 1384581)) (node (lf 1450153) (lf 8412724206189379584058) (lf 1450153) (lf 1450153)) (node (lf 103972048137830297584074776) (lf 16845930564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1693419988264484952) (lf 14899609648) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403111059) (lf 139654889250940) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 8855446081551400173658) (lf 16711622825) (lf 16711622825)) (node (lf 12986944727638820388896) (lf 999883789201260558) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211553) (lf 120960775323736) (lf 3211553) (lf 3211553))) (node (node (lf 2214813711) (lf 98961281433652) (lf 2214813711) (lf 2214813711)) (node (lf 127008023044291) (lf 1022398488803180558) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 999883789738131478) (lf 136905372803303) (lf 136905372803303)) (lf 3342681)) (node (node (lf 12416524455) (lf 117653516173366) (lf 12416524455) (lf 12416524455)) (node (lf 131955422724240) (lf 1044959918857977888) (lf 131955422724240) (lf 131955422724240)) (node (lf 1974511) (lf 10737909792) (lf 1974511) (lf 1974511)) (lf 837764092583575559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139650056749061) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 139652607197238) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241853509) (lf 1022425978204897318) (lf 6241853509) (lf 6241853509)) (node (lf 1085498367650955440) (lf 96768029491236) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13624369291) (lf 1008926172224684122) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 1008923970718318670) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 16846094424) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056411) (lf 12751192124) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 1135001672419295276) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810925) (lf 9150621011627589025888) (lf 68723570810925) (lf 68723570810925)) (node (lf 811043) (lf 8117504219226196017166) (lf 811043) (lf 811043)) (lf 3359031)) (node (node (lf 2617548835) (lf 1008905279020580916) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1130511268542185492) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 107762206408726) (lf 909387) (lf 909387)) (lf 3359079))) (node (node (node (lf 106501) (lf 131950321729590) (lf 106501) (lf 106501)) (node (lf 1062946280693907596) (lf 1135039055815114806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110882003) (lf 124806918275128) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 6789194543922755797030) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 1135043453861691470) (lf 134702591025317) (lf 134702591025317)) (node (lf 794717) (lf 999889286625263628) (lf 794717) (lf 794717)) (node (lf 9408965512754617893054) (lf 7969885257028256448574) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14564139161) (lf 8486466138791496826924) (lf 14564139161) (lf 14564139161)) (node (lf 104465954111648) (lf 1144050660095754340) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074085041039229124) (lf 7231862348601457147924) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244349)) (node (node (lf 125905692565667) (lf 9298140896832749518900) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436383245) (lf 972859989528608790) (lf 5436383245) (lf 5436383245)) (node (lf 1859755) (lf 7231844337501482516506) (lf 1859755) (lf 1859755)) (lf 3457393))) (node (node (node (lf 1630343) (lf 1026922978682372154) (lf 1630343) (lf 1630343)) (node (lf 1071961176731369638) (lf 8486466146488078221370) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076798001593970114710) (lf 1007676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 127554489745446) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 1117024657909678192) (lf 14027071633) (lf 14027071633)) (node (lf 93696104703966975552176150) (lf 8486529212276024311894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 139653010940122) (lf 5903633721598635327502) (lf 139653010940122) (lf 139653010940122)) (node (lf 3178773) (lf 14899773508) (lf 3178773) (lf 3178773))) (node (node (lf 14832328845) (lf 1144037462197927980) (lf 14832328845) (lf 14832328845)) (node (lf 1026930679425286276) (lf 1022408384273760268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 107762072190996) (lf 62129454243941) (lf 62129454243941)) (lf 3375445)) (node (node (lf 2751782949) (lf 1144046258827952180) (lf 2751782949) (lf 2751782949)) (node (lf 5436465169) (lf 1022407286104293408) (lf 5436465169) (lf 5436465169)) (node (lf 16980517101) (lf 14899429402) (lf 16980517101) (lf 16980517101)) (lf 3375485))) (node (node (node (lf 1646737) (lf 138547525812302) (lf 1646737) (lf 1646737)) (node (lf 132503030833321) (lf 9298167921729048674362) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043081) (lf 124809469542470) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 104465953177656) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 6862999537914772619308) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399027) (lf 8855464095949909688410) (lf 34638710399027) (lf 34638710399027)) (node (lf 123710025179345) (lf 7674566188674247294990) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 127558113624156) (lf 3195173) (lf 3195173))) (node (node (lf 4228128783) (lf 1026919677798301748) (lf 4228128783) (lf 4228128783)) (node (lf 1035945575462789254) (lf 1022408384407977998) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803301) (lf 7674566193072293806102) (lf 136905372803301) (lf 136905372803301)) (lf 3473755)) (node (node (lf 15637749925) (lf 131948912164918) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 16845635616) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 999906880153747488) (lf 1974385) (lf 1974385)) (lf 1026915282100977708)))) (node (node (node (node (lf 1597573) (lf 102263507337270) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 1117015860944044086) (lf 33538393350181) (lf 33538393350181)) (node (lf 1531274456747098180) (lf 1044959919260631078) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 679987) (lf 855774093315112996) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 139652607549530) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 29140480991253) (lf 1080983764853276750) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 15235514460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711436586065690684) (lf 990900775847247932) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825475609) (lf 8264979109117012951084) (lf 3825475609) (lf 3825475609)) (node (lf 1564859) (lf 9298240000213807661152) (lf 1564859) (lf 1564859)) (node (lf 1859747) (lf 999917874062229518) (lf 1859747) (lf 1859747)) (lf 3522871)) (node (node (lf 11208532131) (lf 8043744285419708792884) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 124809469132820) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 108861718052886) (lf 614443) (lf 614443)) (lf 3506535))) (node (node (node (lf 1155205) (lf 136348502523958) (lf 1155205) (lf 1155205)) (node (lf 11879669903) (lf 139654889177142) (lf 11879669903) (lf 11879669903)) (node (lf 135804653084887) (lf 12348842040) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 101166210285606) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1117018059967332359) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296319124) (lf 8412697199984778100822) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218715) (lf 101164465455116) (lf 139103322218715) (lf 139103322218715)) (node (lf 3514795) (lf 114361960628286) (lf 3514795) (lf 3514795))) (node (node (lf 6107389979) (lf 1144031964639707180) (lf 6107389979) (lf 6107389979)) (node (lf 5570601027) (lf 1144046262183395430) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 96766955749396) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)) (node (node (lf 6641602578041397330052) (lf 9150593965840568942644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249052440094292082700) (lf 1044959918186889238) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1941613) (lf 90170288537626) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 1116994971229945914) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071961176328683662) (lf 1144031965579231290) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5973401625) (lf 1022435875420307518) (lf 5973401625) (lf 5973401625)) (node (lf 16712130791) (lf 11811651632) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 139654083944560) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 1144039664039788630) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555800657) (lf 7674521152677973508110) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293461) (lf 120959567364166) (lf 3293461) (lf 3293461))) (node (node (lf 14832279693) (lf 1144039661221216300) (lf 14832279693) (lf 14832279693)) (node (lf 47834058006599) (lf 1130511268005314572) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 118757188632596) (lf 66527500738601) (lf 66527500738601)) (lf 3490133)) (node (node (lf 3288670245) (lf 102259816349750) (lf 3288670245) (lf 3288670245)) (node (lf 7584096337) (lf 124805307662368) (lf 7584096337) (lf 7584096337)) (node (lf 16980484269) (lf 90170691190816) (lf 16980484269) (lf 16980484269)) (lf 3473789))) (node (node (node (lf 7379454317793767374980) (lf 981902375571374166) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 9150611983537613340730) (lf 16174686377) (lf 16174686377)) (node (lf 1117015867454570696) (lf 1022435876628267088) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933528) (lf 999913478834225208) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147925139) (lf 8412526040109193527340) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 9150621008329054142554) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961569) (lf 90169483231246) (lf 123709890961569) (lf 123709890961569)) (lf 3309863)) (node (node (lf 4228046863) (lf 1135006070465806388) (lf 4228046863) (lf 4228046863)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803273) (lf 90170020102166) (lf 136905372803273) (lf 136905372803273)) (lf 3375457)) (node (node (lf 1400875) (lf 1008923970718318646) (lf 1400875) (lf 1400875)) (node (lf 679955) (lf 124805576097828) (lf 679955) (lf 679955)) (node (lf 13577312605488510992432) (lf 7969930276531855818784) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 139649519812615)))) (node (node (node (node (lf 1597575) (lf 117656670355510) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 1080989262411497526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 1022424879364341808) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 999903581887250468) (lf 2007267) (lf 2007267))) (node (node (lf 774698310208405636) (lf 1035951068658057312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 1135030259721961550) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 15570108515) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128748) (lf 13959299132) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10805780631) (lf 1144016571476688940) (lf 10805780631) (lf 10805780631)) (node (lf 12819308721) (lf 1144052858850607200) (lf 12819308721) (lf 12819308721)) (node (lf 13134568226422340206660) (lf 127552879132686) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3277113)) (node (node (lf 1351717) (lf 8855401024664405458996) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1022401787874983958) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 114359276273686) (lf 2056429) (lf 2056429)) (lf 3359083))) (node (node (node (lf 1105927) (lf 102263507501114) (lf 1105927) (lf 1105927)) (node (lf 12819243151) (lf 1035930175722340410) (lf 12819243151) (lf 12819243151)) (node (lf 122609976631447) (lf 124808529051708) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114357) (lf 8560145025396877279270) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 139653278638180) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 9298140915524447191126) (lf 34638441930791) (lf 34638441930791)) (node (lf 138553499295962) (lf 107761535320076) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227913) (lf 14899724350) (lf 3227913) (lf 3227913))) (node (node (lf 14698111115) (lf 9150566939844758159404) (lf 14698111115) (lf 14698111115)) (node (lf 13624729795) (lf 1144050660901060720) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8117396136133673811988) (lf 128108608413863) (lf 128108608413863)) (lf 3440973)) (node (node (lf 8412526040113757855876) (lf 8855464075059188760628) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124504285802430476) (lf 1022405086678351898) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584194605) (lf 10335256602) (lf 7584194605) (lf 7584194605)) (lf 3375481))) (node (node (node (lf 1384583) (lf 139650459451399) (lf 1384583) (lf 1384583)) (node (lf 11216124826914660876304) (lf 8855419042361449857082) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8120967257) (lf 1022425980218163268) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 114361021104176) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1135043454599921784) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 9298276023513268551766) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401323098192) (lf 7010456380421731205134) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 118761215164496) (lf 3277079) (lf 3277079))) (node (node (lf 120957017735308) (lf 9298276000423524368428) (lf 120957017735308) (lf 120957017735308)) (node (lf 98531217821732469624815622) (lf 1022438071088152588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 127553281785876) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473751)) (node (node (lf 7046832169) (lf 1026922976333217846) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353737) (lf 1022431475360464928) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 999900283083882528) (lf 7584211023) (lf 7584211023)) (lf 9060139013))) (node (node (node (lf 2885787659) (lf 1035945571099918422) (lf 2885787659) (lf 2885787659)) (node (lf 3959857203) (lf 9298194943326812946490) (lf 3959857203) (lf 3959857203)) (node (lf 9150593986187843141784) (lf 13959454800) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531562716496056) (lf 999920075904090168) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 84023517546404981246148614) (lf 94563234922540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 9298239996915272777818) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8302034753247350751392) (lf 990869989521588238) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522861)) (node (node (lf 1319065) (lf 8043618184630142189620) (lf 1319065) (lf 1319065)) (node (lf 5973286981) (lf 16845488142) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 990874387568099350) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490145)) (node (node (lf 11611234467) (lf 1135024762163740726) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 1022431475628900388) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 118757993938976) (lf 132507192074449) (lf 132507192074449)) (lf 963869285364187188))))) (node (node (node (node (node (lf 286731) (lf 1035926879402246196) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 1080983764853276726) (lf 12550758563) (lf 12550758563)) (node (lf 5973368901) (lf 1022418281623388198) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367919587504) (lf 6789194542823244169252) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11476787339) (lf 139652339114070) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 9298276008120105762874) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374874) (lf 1044959922616074328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007675) (lf 972881979022753852) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 1035922479140749356) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 8486529217773582450784) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 7674728318260832927758) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 15100813465) (lf 9297996781644673400884) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 1022418280415428628) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 7674728322658879438870) (lf 893003) (lf 893003)) (lf 3457381))) (node (node (node (lf 1597587) (lf 126452763508790) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 1117019159478976566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511405016791359471638) (lf 1044959919931719728) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 120957285662756) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 139653010202720) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 1117024657037197390) (lf 101716973740181) (lf 101716973740181)) (node (lf 761947) (lf 82472767504396) (lf 761947) (lf 761947)) (node (lf 1148555360443678910) (lf 1818684) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14563877013) (lf 8043744281021662281772) (lf 14563877013) (lf 14563877013)) (node (lf 12752191664) (lf 9298240002412830916708) (lf 12752191664) (lf 12752191664)) (node (lf 134705812644005) (lf 999887088138846228) (lf 134705812644005) (lf 134705812644005)) (lf 3473723)) (node (node (lf 88255274414894044026257412) (lf 8412697181293080428596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698504331) (lf 82470016352278) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 14899396630) (lf 1958091) (lf 1958091)) (lf 3375473))) (node (node (node (lf 1171591) (lf 981886982408585274) (lf 1171591) (lf 1171591)) (node (lf 16040583335) (lf 8043744288718243676218) (lf 16040583335) (lf 16040583335)) (node (lf 9076798002144061571222) (lf 127558583386172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 114360350015526) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1135033558995271782) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 9150593984532266614870) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621479638) (lf 14899314700) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244301) (lf 8117540277710028996676) (lf 3244301) (lf 3244301))) (node (node (lf 14832378011) (lf 8855446056262632734764) (lf 14832378011) (lf 14832378011)) (node (lf 827461) (lf 1022401787203895308) (lf 827461) (lf 827461)) (node (lf 9076843046387410583718) (lf 999903580813508628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457359)) (node (node (lf 10847144912192706764806) (lf 9150620987438333214772) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1712209) (lf 1022438072027676698) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 114359544709146) (lf 8389500973) (lf 8389500973)) (lf 3506553))) (node (node (node (lf 1646725) (lf 131950455947342) (lf 1646725) (lf 1646725)) (node (lf 1450129) (lf 8486511182484352008250) (lf 1450129) (lf 1450129)) (node (lf 123709622509769) (lf 1022431477910601798) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264484920) (lf 127555160834096) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12013723795) (lf 139654889177095) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 9150593986731289870426) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212121) (lf 84671925010446) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 14899937368) (lf 3244321) (lf 3244321))) (node (node (lf 4228128795) (lf 963869282075590708) (lf 4228128795) (lf 4228128795)) (node (lf 963880284776317062) (lf 1022399588314824718) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404873) (lf 84672461881366) (lf 132506789404873) (lf 132506789404873)) (lf 3359067)) (node (node (lf 15637749927) (lf 119852807864374) (lf 15637749927) (lf 15637749927)) (node (lf 131956429430928) (lf 10738229280) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114718439) (lf 7674701306558673305632) (lf 17114718439) (lf 17114718439)) (lf 94567060324396)))) (node (node (node (node (lf 1138821) (lf 139650057412660) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 1026943867054456886) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241853461) (lf 1022431475763118118) (lf 6241853461) (lf 6241853461)) (node (lf 1085497268139327664) (lf 7010591500505180471332) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7453250302387237781643) (lf 1008926172358901850) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 1117010363385823310) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610379350171) (lf 124809469722716) (lf 122610379350171) (lf 122610379350171)) (node (lf 2056379) (lf 990899676335603772) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 139649519894572) (lf 2214797333) (lf 2214797333)) (node (lf 1423205656064114740) (lf 9298194964217533874272) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876195) (lf 999913476015652878) (lf 1876195) (lf 1876195)) (lf 3408183)) (node (node (lf 2885984291) (lf 1080962874132250676) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 7969885235038023893014) (lf 909355) (lf 909355)) (lf 3408231))) (node (node (node (lf 172037) (lf 131948911968263) (lf 172037) (lf 172037)) (node (lf 1062944631225090188) (lf 139654083772470) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748167) (lf 1022421581366280248) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 8560081975002093977638) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 1035953267681312868) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 139654620708942) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 90169349013516) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 108864402407486) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 8855401020266358947884) (lf 1269787) (lf 1269787)) (node (lf 12349472928) (lf 1144052859119042660) (lf 12349472928) (lf 12349472928)) (node (lf 9003074085041039229092) (lf 999889287162134548) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)) (node (node (lf 125906229436579) (lf 1144034164199866420) (lf 125906229436579) (lf 125906229436579)) (node (lf 6241787917) (lf 1022435872735952918) (lf 6241787917) (lf 6241787917)) (node (lf 2056363) (lf 7674566195271317061658) (lf 2056363) (lf 2056363)) (lf 3482023))) (node (node (node (lf 204817) (lf 1035930177802911802) (lf 204817) (lf 204817)) (node (lf 1071953479747289230) (lf 8855401027962940342330) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777753) (lf 2056252) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 8560118009296671146032) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1117024658043895920) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 8855464093750886432854) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139653010940118) (lf 7010438366023221690382) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195157) (lf 127556503011396) (lf 3195157) (lf 3195157))) (node (node (lf 10805747853) (lf 8486529189186280128556) (lf 10805747853) (lf 10805747853)) (node (lf 125357547602052) (lf 1022413881831981068) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500755045) (lf 108861583835156) (lf 66527500755045) (lf 66527500755045)) (lf 3391829)) (node (node (lf 3288670247) (lf 9298276004821570879540) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1022408385615937568) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 127553684439066) (lf 16175177901) (lf 16175177901)) (lf 3391869))) (node (node (node (lf 1384601) (lf 17046741070) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 1144037463137452090) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043033) (lf 1044959921408114758) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 7969876246530466807864) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7748434236364146507923) (lf 7896017206044386557996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 9150612001129799385178) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025179297) (lf 8117288046444081840142) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260709) (lf 15571075176) (lf 3260709) (lf 3260709))) (node (node (lf 1812127759) (lf 1035926877187260468) (lf 1812127759) (lf 1812127759)) (node (lf 1035945575395639430) (lf 1022413881966198798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 999887088273063958) (lf 132506789388457) (lf 132506789388457)) (lf 3490139)) (node (node (lf 12416589993) (lf 138546787237942) (lf 12416589993) (lf 12416589993)) (node (lf 712787) (lf 1022408385884373028) (lf 712787) (lf 712787)) (node (lf 62129856913489) (lf 107762877497376) (lf 62129856913489) (lf 62129856913489)) (lf 1080958477629521964)))) (node (node (node (node (lf 1138823) (lf 102263641554998) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1135030259721961526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531274456747098132) (lf 15235072038) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 13651140118577370775602) (lf 122056797028388) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9731940491) (lf 139652607197191) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286629) (lf 1117012562409111630) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 16846127196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050138345532) (lf 13288128572) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972959257) (lf 8412553061706957799468) (lf 5972959257) (lf 5972959257)) (node (lf 17114325179) (lf 1144046261780742240) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 118756785979406) (lf 1876069) (lf 1876069)) (lf 3178809)) (node (node (lf 12013838499) (lf 8265105214304626065460) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1044959918052671508) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 7969930271034297679894) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303))) (node (node (node (lf 1220741) (lf 138547391594550) (lf 1220741) (lf 1220741)) (node (lf 12819243175) (lf 963872580610670650) (lf 12819243175) (lf 12819243175)) (node (lf 122610110881943) (lf 15235219512) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 972868784883204134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 8486484176279750525014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 122055186415628) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 118760007204926) (lf 3383707) (lf 3383707))) (node (node (lf 12550627475) (lf 8265123224305089069100) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 9298276032309361573990) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 7010591491709087449108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)) (node (node (lf 8412490009117514285188) (lf 9298167918430513791028) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688330010636) (lf 10067140630) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7584194661) (lf 91269800181786) (lf 7584194661) (lf 7584194661)) (lf 3473779))) (node (node (node (lf 1106053) (lf 1135009369605242938) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 8265123232001670463546) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 12751495230) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 104465416306736) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 139654083772423) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136281) (lf 9150666042126304673878) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555800609) (lf 8117243010447808053262) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326229) (lf 14899789894) (lf 3326229) (lf 3326229))) (node (node (lf 87971266199692) (lf 1144040760732860460) (lf 87971266199692) (lf 87971266199692)) (node (lf 56630687899719) (lf 1022425976460066828) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 999920073488171028) (lf 66528037642281) (lf 66528037642281)) (lf 3359063)) (node (node (lf 3825541157) (lf 963872580610506806) (lf 3825541157) (lf 3825541157)) (node (lf 7583965201) (lf 1022421579755667488) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399366828) (lf 999890387479085088) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506557))) (node (node (node (lf 1138699) (lf 1026938369496236039) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 9298185936127558189114) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 1022438075651555408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933496) (lf 114361557975096) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12147957909) (lf 9150395803058917769260) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124557991190806554) (lf 9298194960918998990938) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890896033) (lf 91268994875406) (lf 123709890896033) (lf 123709890896033)) (lf 3375405)) (node (node (lf 1318945) (lf 139650056765492) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 1022438071222370318) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 91269531746326) (lf 136905372803241) (lf 136905372803241)) (lf 3408225)) (node (node (lf 3959791659) (lf 1026938369496236086) (lf 3959791659) (lf 3959791659)) (node (lf 6107619411) (lf 1022424878559035428) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 8117504229121800667168) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 139649520558124)))) (node (node (node (node (lf 1204363) (lf 119852807667717) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1117018059967332406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106587207) (lf 1022431476434206768) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 8560145024297365651492) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 1117015861816655968) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782372) (lf 139653009899598) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1810525) (lf 15571116136) (lf 1810525) (lf 1810525)) (node (lf 139105000128732) (lf 122060286918716) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12416393367) (lf 963864884029276204) (lf 12416393367) (lf 12416393367)) (node (lf 12819308705) (lf 8855473108646722584676) (lf 12819308705) (lf 12819308705)) (node (lf 13134568226422340206628) (lf 7969669061156398088212) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3309881)) (node (node (lf 55528894308389) (lf 9150548929844295155764) (lf 55528894308389) (lf 55528894308389)) (node (lf 647243) (lf 1022405086409916438) (lf 647243) (lf 647243)) (node (lf 1941707) (lf 8117540252421261557782) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 122887) (lf 102263641718842) (lf 122887) (lf 122887)) (node (lf 16040583345) (lf 1080966172667134010) (lf 16040583345) (lf 16040583345)) (node (lf 122609976533143) (lf 118753900298300) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 104464745218086) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715087) (lf 139653278367751) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 1144034166481567830) (lf 34638441930775) (lf 34638441930775)) (node (lf 123710025195735) (lf 114358605185036) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260681) (lf 127556100358206) (lf 3260681) (lf 3260681))) (node (node (lf 14698373275) (lf 9298140892434703007788) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 1144052859924349040) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 101165002326036) (lf 135805189808295) (lf 135805189808295)) (lf 3457357)) (node (node (lf 1368103) (lf 9150611980239078457396) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 1022408385213284378) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 7674701303260138422298) (lf 8389501029) (lf 8389501029)) (lf 3408249))) (node (node (node (lf 1646727) (lf 139650460082234) (lf 1646727) (lf 1646727)) (node (lf 1450157) (lf 9150566947541339553850) (lf 1450157) (lf 1450157)) (node (lf 6510288921) (lf 1022431477776384068) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 118759067680816) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 139654620815480) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 1144050659156230230) (lf 12416622761) (lf 12416622761)) (node (lf 12986944727638820388896) (lf 7231817309306648477710) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293463) (lf 120960238452816) (lf 3293463) (lf 3293463))) (node (node (lf 120956615032972) (lf 1144050656337657900) (lf 120956615032972) (lf 120956615032972)) (node (lf 118210990497987) (lf 1044959917515800588) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404901) (lf 7010456384819777716246) (lf 132506789404901) (lf 132506789404901)) (lf 3490135)) (node (node (lf 7046897705) (lf 1116994970222805046) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353681) (lf 1022435873407041568) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927759) (lf 101165807632416) (lf 7449927759) (lf 7449927759)) (lf 810742499852582956))) (node (node (node (lf 9597722763) (lf 1080981567373705302) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 1144040761672384570) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454455960) (lf 15235416144) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121530463204868280) (lf 120958627840056) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 83573018345606) (lf 963864884029079596) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998078618) (lf 1144046261378089050) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764448) (lf 9529950222) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211569)) (node (node (lf 15100813465) (lf 8264979113515059462196) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 1022399588717477908) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 10066821142) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3514795)) (node (node (lf 12550774955) (lf 139652338729014) (lf 12550774955) (lf 12550774955)) (node (lf 14698569923) (lf 1044959919126413348) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 120957017227296) (lf 132507057856721) (lf 132507057856721)) (lf 1008905281637974068))))))
set_option maxRecDepth 524288 in
private def p27353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14da47ac7cb0d89232e09588bb819601d2400c7ed109616943038605100200e401d8ca11806146c63248b986160c243ef4801819e186c311867703de3f8c345862b0b4a01d47aa804d0a86232c6508c190a6a31ca3f6c84b0c56188c2d2861b1fca1fb42b686070c0a14b433b852f03de033c01d8075003607bc171827103691fb642585a50fda20040f785770c0d212e31185a50c3615d43028805872a19d2400c7ed1fca201445c868f189e09dc40048058fda3f942d785a50d1e182c45d8c4f1002032411682e3100a326c4c04805861223d2400c2e3100a3ccc4258309100120164268309100922ee3458b2e8fdb3f94311861b0cee15dc2ba87ec917322e445d8fce8fdb30e46278fdf0fda0c1c184829912a627045cd4fdf8b4a1a3c426884b1fbe3f9c03a47ed8c5e16bc2d2861b11ea0ad401b87ed117601d47e78fe78c16033419747ed861600dc4e087ed00ea3f3c0c0832e938316bc138832f029e08b247ac8051382200418580751f9e23d404d822c9fcb18bc311868f0c363f8c2b68c4f05ce19e461c812b024e0ad45cd829913822604197830b04e223d27f1c6230c3619d4096867699370c3448b44c7898e326a7f0c74d082d3f7e426884b1f9d3f7637686ba8e971af43dd874a9fb709cc03a4fd9917a230403a4fd7825a01d27e9c26906593f3e13b827500e93ed613185e504a13e6e7cd8efc9f2b1a2c2f58f949f5f1a1413f81351e26121c395c72b0e621dc24e7c68b0cb2179c35343e787ce1d9a3d3c6511f690ede1db898513a216842ce8599062e1e767d786a68eb71dac21586b78f861d6a1dbcfcf0d6e273c2ea88f703ee17444df85090b9a272c34385b5132217741e585970f3a1f6c3c087390f4e17dc1a38521042e0eda3cfc5dd0796165c3cf83c08e931dfc3a44fc9819e01d27e1c7310e551ade7e986b711ee173c34389d11fae3f243ea87cd0f9e1ebc3ed87d10e8e1d9c3bb8fd913560e847e14fd9939613044da83e113220f24271839f0bba3b7c1e1848f02ca371a7ebc4ab096226ac26089b49fa73f4c4e84fd584be09327e9c59d0b320c6435547938f5e1e4a35bc6870b6a0c2c35b830b0e4207dc4b98fd18d0e09fc18982f09f9f0e7c4c84fcd9e4e1f327e5c27f0d0e167c2ce85991e020bc40978311093a189c3564fc98d0e16d43494fc787ee12127e2c6871f8704d42444fc1843217da7dfc35918e11cee39d8fbd8fa21dda7ddc13f06013ee609f8f029eef142c7bb4fb78b5618c424d4fb581f60b3a7c7c3590a6d3c8606080a48d3b173434e4ef9872601d277ac3c70a961812181c68f1dea0c0c77c828705123e3a34fc68f0d3e1a843108f208d7f1afc02a4ef58d1e16c410382091de93ece373871b8f761c6a3cfc79f0fa21d0a38fc7730e3d3ec61fb84249f5f18a417e4fad8bca182a3d0c7a10b2d3eae2f186a49f5312d434f861f09293e9e32d86a49f4b0d6476b4f8d8d1e18d414382891f1a1272359c6b30f9d3e8e1e585f68d6f1adc3e6869486031a3c101831506013e8610185b29f3f1a3c101831b0bd60bf431486ac9f3b1f6c3b3477d8bc61aaa35ac6b50ef93d7e02a8f5f05b93e6e2c386929f33039408244798d1e0c0223ac4510849112e23a807108f111162258627088914ee285853a9f2f171434c4f9586361a9a7c9c6b70f3a165a3b7c6b50edd3e4634783028ed31f443b44f8f874e3e361d2802a9f170f2c1dc4f898baa08a27c3c5130a2a00aa7c2c7d50e7f1ebc39f4f838bea3e063e787d10f513dfe1f884a709093df63e187909ef716a42cc82289ef316a42d282fc9eef0d6429d4f758f261ebc3ae4f738b2e1db43d787a09ee3048407f4f6f87de108a7b6c48507723dae3b387db0e713da63b387db0f993d9e2f481c89ecb037407c4f638bd23d027b0c2db00aa3d7e38e86bf8f4a1afa15dc03903c206540dc42b18562188415d40e387f2125a070c0e301c218da7aec28105f910d61c483e4885b10b421a86369eb700dc09280749e9f14f41c68f4e9eb306540db4f5783c607841144f4f80963d3a7aac04b03ca01d27a9c1db05b10006003800103ae068a7a8c7cb0dfd3d3e0e4802906d53d361c483e89e9701341c680749e93380c2f88dfa9e8f0c746ed4f458a221a2c32c86369e87053c15c46ed8f961bb2009c04b00253d060f0804b032a0722009c1c9002601d2399c7c90e653cfe34586531e753cf634184890ece1adc3e686969e7717ac18c86a69e7307fc117814d06053cde34485d10c7e1a7279ac689097618e434f4f3385ca0b9c03a4f31872e01d2797cf2f0d2e1f3435b87210f620bc42c986169e5f16142c4861705e23cb63da87c30e493cae03484769e531d042cb86b50f453c9e3ed872087cf1f6c3ba43e187c201b41f34f2587920e7c1dc4ef39de61272781c68f1e053c8e2ea822c9e1314242e18f089e43168417e4f1f85020ae278ec45109b93c6e287852c9e330b8c15a4f178c721a2425c869e9e2b0e4433a4f13826a0bda788c6391e1f1a2434f4f0d8b8e0c3434a47238fa21c8a785c6890d393c260d085209e0f0f2426e4f058d1e0bf2781c1ff06013c0613f82f49dff0a1c0e44efd8d0a0fc425484849df70cdc1c3863b06993be624d863506053bde25684149deb126c779c3ff080200aa778c33d06dd15ee1cf8359078115e62bc80730af5) (q (ReplayFast.packedGroup 6 0x1c363ed870c8de71e9437946ef8f4a1bba364c7a50d911b463dd86d08e2b1cc438a470b8e621c2a37ec7310df91d7e3bf875e8eab1dfc3aa47418efe1d023cdc7af0f41064e3d781928f0b1ebc3d646bb8f861aea3b9c7c30f811c1e3e187068ea31f0c3a847658f861e12397c72f0ec91cde39787368e071dcc3cd46f58ee61c0a378c7730de900363e5800c8d5f1f2435746eb8f921bc230bc7b90c2d1ba63db86168d831ec430b45978f46165a0c9c6eb03251aee374819280ab1b0402a46b98d760152358c6b900a90036358800c9ffb0d1c2e083bb012208bc0ce852085e31a1c17842f78d0e0bda179c68705e50bd634382f48d271a0c34946978d061a5a244c68509111236342848c890b1a1424244878d0a121a245c6850915147e284851e8a431424290433d809a0cf264bc047192d3dc60248f7093831a2c4e04f21808e3c82400c5111001131e34484c69f6b07ec7da477d8d161df234ec6890d393eae3458faa9f4f1a2c7d34f6780963d9a7b2c0371ec93e260ff8f889f3301247cc40e38d1a038a7aec68f1eb93d660f08f589e9f079c7a74f3b8d163cea0e4c04b03910dae026836a86df01341b74369809a0da21b3c04d06cd0db6026836c9de3013477846a98d161aa2353c68b0d4d1aae34586aa8d4b1a2c35246ad8d161ab20dbc039036d12663468498892f1a3424b43058d1e0c1224ec68d09391256346849489371a3424d419b8a2a066a1a1c51306851526288854882030124080410580920412081c0490205029602380a4813b00d404e40f9806e03e207fc04901fd14be287852e8a63143c29845478a22151a2a2c5110a89150e28885428a8314442a041b5807206d20dec039037906e601c81b8837700e40dd434b80760d2a1a7c03b069d0d3601d834c86a300ec1a842ff8d1e0bfa786c6831e1914ce28785328d431a24350469b8d121a6a6b5c0471ad531ce3418c7290971a0c42544838072120a2d7c5cb0b5d38862e78e209f6f1a347db4efb80763bea657c219042a32ba7fdc3591db11abe357800c9ff30dd41ed4ff782ca33e2044c0890b6536de6db8dd902ca33da7facd1d02ca373a7eec4571b413ef631b80ef1d293c061fd83fd00553bfe6f28e9d09b63a8274ac5ad0b56023c7c34e3982c2056c040809c9b5b3a5429a8e389ad7030c64b433d867a0da2675c61d0c4a19d264bc089014931ce342868714c122ee31d856d0ce90bee17d85b29173170c0d0821c90971a14582433f867e1fe602684448cff0e7c1e483c28a5b18ec78a852c867f195c2228447067e0da233ec67d0c3219fa3f1c5050e4311c445d46f79ba6349c14d8ddc8907017400d81b885fb33ac6b5816f1b59015e26380650072015c01b8fdd0d02159417e848318e61f8a241c037007231cc2638f3f1fba00ec2d787f9117a018403280630d021594033801300ae09a42f282fd0a963cfc425824d03ea16c442d85090b8e1a0c41c880f119209ec32781a10a3e1bdc3c287db0f861c843d887d31e02185c34b812f09060fb424f849b1129212e2e385e51e7e1a0c188885b101e07dc0d0827d10961bda3fcce211e7e1fca17ec2690bca080c18a824d1dfe0bf23e7cfbd0f9d1f8e01a8039192e22e43fc830d0fc510c630f84310cf13fce2df85090d061e0438287cd0a420a8c20986968d2b1a0c34a4fe98a223fa237bc5090f021bdc28f821d0a96095c3034ff18ca63e527f7c7090df71ebc37d4fed9c32351414d8e6a9fd70e8c77e4fe98aca195440047478f5e1d1a7f3c48f02813f7679f88e49eeb0a2c31b4f51806e00e46394f2d853e1e1e3c387af0e11388601a8039192f098c0fd822a8df31e143e186f898e70b8c1584c658b52182a5fccf2d0c2d2e3628d8c9e96c7073460a4b55868e38824e0c5e30d4d212e3ed872105e120062f085428fdb12b478e47678ece1f6c3ba84dc8fbf3dac1d947918cae11a433a46818bca09a430345af8a1e16ba317c7910f861d122d7c63b0ada14b2263c4c7006a00e440087ed0b5e1a04301822b0d1623942a5862e8e971ebc3c34681898e00d401d874a8c5f16fc01b8035007200ec28486810c5e186c1a384b30a3a2d545c68bf90f0a1f0c3e9869704360a7415c87de8e97320463283ad16c51af63dd86bd00a90f6e1ed874b00a918b602a8fdd0345188e3c287c30fa5169608f8074898f20044e0862d0b4a182c425868d0d16188c30d82771f9e3ccc33c846f08e6131a5ddc8cb107619e236cc7c90db122ee2398074907704a445d462d808e013441d8673177631cc31647b38fa21ecc30b4c73990231cc1df8b7c8c5b18b4024804d0c4611244308c8d084231ca5ddc049177520ee024868b10762eec64b82c11871325e0258c1893831fb4400884b192e188c30d8f750cf2180c4e08f328d9f1f2c3674c9790961fb406483df192d1b163628f5104b9245618489149fcb23e4184891c992f145c64b8b629fc7015404a88f50d753f7e373817a992f1a341a884bd18ca0ec464b4f758a2e1a347ba80c907be0d4425e8c9718ca0ec45b14f758c0615dc2d785a51eea300c6504f759eea27062d280470b5e27027bac68d0d1601d423784c68e37129c2568ae88e03096c16d871b0e0132862398c9b87be01d2601c0471383012c12747118f861c423dac7c30f6a185a365c7c90d95254e32684231eea) (ReplayFast.packedGroup 6 0x3d9c0ca852e8a5b14b42608a13098a27e44f68f3f1456115c1f083c908963b72824c33706cd403e25890210792403c3eb50478d2a3f341794ed18fa61d441a384149be7170422883ef095a370e1a3841507661cfc3a9452d93da281c6e189f90a5a3b446f98a2b07ee114c83a4df3874618e431d8a2d1be62872296cdc3140e27e42968ed1a03228b2512c75f0c2d14b67688a2b1b8627e42968a07144a287481bc3f708a63bca815c3990a8128962e88a249dfb179c32c85490a82079c2c14ed19b863cfc2684df38b7e3bf425490169b87416c2964a2589761a6a3edcdfb1be60efc679452d899a115427dc319139d11564f687db0a5a11546e18a251da227e41ac8ed7071613ea417c4111ab513ee1c484b709f51f6e4f68a070a5a28944178a2b1da227e480c87db14593b4622a9036905f281c512882f13f24184517482f8a5a370c238845500e2195c1fe838910570614281452da0a21156415852d13f211545168a2513da20bc51590470fb70d642ef864d0a160fdc3a487af0a9e28743ed876b0d6e114c211482f944a20ac29689f908aa28b4834863920d61342416c5d10c7e1a6a415ca130a5a27e422a8a2d1b8628944f684cf06b220ac5158457209e20b483d8ed3209240aa415c9ed142618e432983e107923b441c5838d0ce914b682d852d098a28ba296d01b09991156296904b13f227b4512882b105e1154823d047140d41e6259901ea097416c296c52d209641e44f6507f8f5e199483ec7570f79413e1c58395209d41ee039807100da3d2c1cc8ed2a0f328944fc83591456284c32385c520f1400e171867c8a5b2894509900313f219346e189ed099e0d64329852d20f3114425783ef08461a4c83bc6b30eb1400e6e186570a5a12bc34987cd1f3a400c517452d8b6a16fc50e85710a5941d679b8ef3143941ce3b78616a0930e1c2e890489de70d1c77950718c723ffc1cc8678a0731acc3df4dc39b8640e2837c44720db039482fc11f01fd414650989ed07c20f247704dc39b8641448368a251456416c4fc89ed06da0d6482f84531da541b68288a2520b627e48348a2ea0d712d478750698982281c83089eca0cf07cc2be5051a0a228ba832c1ff1f2141465098a25203627e479f8a2b08ae27b41b6905106b201a423e8ed2a0c71dcc3b550618bbe142c32683590e921ebc2a583f70ca6418451686390cea113c2119045a08a1d62830c82b105e11523a4c3a307ee1e3c3ca87690e921d7c24683c502de10aa22ac3590bbe0e8c1fb86850c9a142c77e876d0ed61d1c3c986b70f6a0f141e087af0a76108c050838303a6064422a80550de2070282fc12d08f5417612882530402072282bc3f708a63bf4829c42320671adc3b546f58dea015280ec27d05e53ea602a86f504b53cbe2e08f2e9de7129c7d4878c9b87370c829901d00de40cc79c846b145616047798eee9db336142108eb69b87414c80e806900de28944f690571456160482d89f906da0d647398ed90cc63b4c09581211be636540b481631b85416e2618a2ea0b33da434b5057a0a64074239806f0cfa15f431d86790ca628ba82ac2031e09414e825901d00d241464fc8a13144a27b41b683e906b2413e1e48ed09def0d1c22883ef1ded413607e86d90d61412e80d8a2ea09318fc78d4f398cae01bc237867d1e7219e280ed01d2071411e2608a2e8fb718fc2e887db0d35407680e8a2ea08b1da43c6501da03a2894418882d098627b41b6810313f20d648228d949e4302147905045863240f4757832d02ea05c40c48dc39a16370c821c085014941062f5903f8ca61a9281ec26704ca01d281dc4a307421e8281cd033206f28bc81ac5eb1f4d40ce4f68a2513f20db47d25031863240be2f586aaa04b18fc2e89024a05b04d46e4502b9456289450e85790a9e3ba2814c3e709c1409e20a87550f11409625c869aa03b407451750238d664086258901f8b8a1a4a80ec9ed1426289480d89f906da0d6479f8a2b08fa115c769501b8cb63cea2bdc3c90af540662e284ab201a405e7b48692a02b1d1c3b6501388ba128426e501182ca138a807c6b509b93c762578f1ca01b0fdc255900b87421212804cdcd02c6369a803c4bd1dc94016679816b19b5400e26289ed1f8e281a800c1e903793ffe31c86769ff307c42be4fc787e23ebe1d1848484df09bc13580749f5310543a8876a9f37009c07f4f8f81ca03fa7bfc45d0cc93db61d084889ec3015437a825c87fb111422183fd01fd3d1e25f83f909293ce631d857c9e5f0d1c28e4f1383e216023dbc4a90f6d3bce74086631dcd328619b836a92a704547b0483b88a619923edc4b5140e1e361d0878c8fa301147fc479f873e1e7a3e5c6851ed91f263478f388f871a0c79747c18a16254a3ddc3dd19411ee61898fae8f6f1a0c7cd47b18d1a3bca296c50f0a591ebe3268f8e8f5b1a347d4479d8d161e723d2c6871e2515ee2ef857a8863189c21847a383de20ea3d0c6851f8d1e363428f7e8f070c7c7a3451d8a121472079c02f01e514de2858536834f00c40d341a5806206920d1c03103450256016809481fb010407e40a3807e028a0e1c0430385071602181c48383010c0e041a9806206a20e3c043038d0d76022835c86b701141ad45398a1614e23a7c7d10e9d1dfe3e887828d831f6c36047578fb61e32398c7db0ead))) (q (q (ReplayFast.packedGroup 6 0x46be2e690fea1b3403425590d8a35b46b433e847108e6183e7e7860d8c1e166430651ad87be13b41ee8f330cf946ae28587aea35318e434e51a79ed2122a8d2c6931ed23eba81cc693207219928d1c27b0ca21b02808c3cf074617742dc84a50d261f543e687d70e8e3e7435a83c320221222356c4c50d59468607d8d9ca0ff1774285855120fd467e08f81028eaf1d5c3e6519d8faa1e142f94f8d893a0e9c7c6519b87f2110a7efc6bd1fbd46662e9822ca32f0e7c1e051958aa61992417cecd105e3b9a8c9c4bf01c546460598259012a23d437f518fa2d2199283ec66520fa14da204c7070ee61ed415084090cd146363b987aaa31719742a0518987660f1c30251878abe178430251858bc63e9a8c1c74b0ed946063a087889e2b0d441c98f148d4b1304352517f83da06f28bec39306a145ee13d86c0a2f30e4c1a651778e8e0f028bac345076545ce09a8486a2e307dc178516f8c520aca3d4c1b30ba608a23bfc77f0f5145b62a9851f22d2199a8b5c5530a3945a63bf87bea2cf0a1407a82b4a2cb03dc137516386121a52867c5d3219d458625786928cdf19bc8afc4a1095e24fa02bc57700ae01d2337c9370952252a335c66f0cd618da8aec10122b703a4073863695fb15f457e8582a2b303cc16c871f0da9070e29a81c2a2af047c0f282e88bff1bac0e045fd8bfe17f42d951558b9615fa8a9c4f30c151cde32185328dc31cdc37051518bce1ab28a7c4db1dcd4536037847ca297033c1f5514981920fa28a3c00903814516095847c9ddf17c4777514382aa08ba7c1c5b91f0545062cf85b1045144fe0eb80310082042c35f5131817a44c289ec529069903ae0758636a277065c0dc513989e611da89bc5270371028e03c80a280ff01fc05e80a4a26b07a40dc4f839f061a4a77cc03b1df10f6e1c084db01720f6a899c52906a144c603f809ca25f192c32489fca25b19a4895c6c10f7934b60178033006234b2608cc69182214d464351298b8e1a52893d0391f2d44967808446a24718a431a844699430e1c6505121831a068a88fc223036d0b3e167848f060144760ff91090c423e42878c3ef082d1b6e08e8102884b03cc36786da859f109416790f109761332674c16f19d1446e32082811e1616847c842cfa14e0b3c2479116a233142c5125117862e444a88ac3ef21bd444e17f84790c5216a435351118b8243ca887c6c90da544361d083baa217039408042cb84f60b2a881c0fb059541861e48a3e8f2f113c83044258f2e440c21251098baa3c2a881c4bb2205441e0d0851ea20b09ec3da510389021332212c48108491e5e24087970976120485b50a7862e1e76853879d1e15440632387b4a1ff190478550fd8b121a5a87dc1fb045943e60fd8250a1ef04d417a50f583420a7a879c3470a41439e0d982b8931f0f244c74425884a439c59f4425884a439c57f50f18f2e3e7c57f50ef85c643b612f832ea1d711a449d50e98c863c6a242c591090943362e390cc9ef31aa435586291ef1439e3cb9030a1cb01fc01550e38bd61a92870c5c70d2541ce327864b16612bf632a854893db18ec4f64af38caa435a3cbc2cf0f2e2bfa576c6b3203d26a612f832a9277195c86b4797859e2cfc212c49f08491e5612f8761862a0caa38ac315218510961d083f1090a1dbc3eb901e879b09ec86542cf897a13ac273849f08aa130c1e68afd15b22aa407d865107ee0e8c242876b0e221adc215835306b22ccc32c89cf0bce15241888317037e2a0c13f82ce879b127c22a868320e62ae407d8651079a2974189827f07de1f0c1858309127626a430a8afb08a610943ac87610e9e1ecc38a84170a120b2c0788aed05a206cc15846158ca6435a1e6c65101f62a5418b89cf15e6177c1ac90e10a761e543cb875f0e2a10ac30a83cd0599438618b81bf0bd63cec101862904aa09347908304a0e7127c1f883a1090a1dac35b83f10d06127c22a90a51e7e436c83950df81f643762298424a14b0c5c8525073a0e62a045278fb181f6114c7d850db8ca2192c56b50d98b8a416286bc63d05c619e286ac0fb06b210aa869c11b01fd43461408f90a19f06cc29750cd861a1a5a865c50b0c9e1ed2864c28105fd431e1898a84a18b0c4c13f813505ee16547e250c384063d72860c1f706163f42839c13504fe41ca85fc1fb217b097c11650bb8d821f3285cc27f0f4d42de79d865b099142d65128424a16703ec328847587de11d2858c0fb1f6141ce3dc84870b2641ca78cc63d1e3142be2d8822ca15b03ec3288fb0a15709fc17950a98242040a3cec5990b421e72853c6190c423de435350a58bd6080c3ce50a3840e3c12850c06907d5427e14082b4a13b047407f509b8d9e1ae284cc1b30ba614ca84bd021212b3da43c6509383ee09f417a50918baa1a6a847c6690ee61c92846c1ff1e09422e3a887730f6a105c1478668a1131acc34950878b7e1a4a842c1ff1eb9420e25b8eeaa10306ac1145051896e13fa296c65520a1115622a852d20ea28ba83dc33b069541d632c85e70d4941ae18a9054a0d30d4c21150618a9619d2145c0210515416e2a583530a8141462b0904a8a5b14b451743cd85a20ca2050c0a1073e0f341e1504f8caa158433a8433209717a42a04303827e0c0a4fcc7550fad27b632a85610cea19dc22782e508460d4c2a085470b32) (ReplayFast.packedGroup 6 0x15d402b525b8c424232157c125055d3d5e2cd8f56a2b304448ac43db822e0f6a82bc64920ad437e32890de8f3f16ec3cf47cb87421f2a88ac65122293ce60388f38a40b0e3c92d51ed8222481235dc1cd23d909b62e7826c8387074c0e1450d8a1a1aea0c9c50d03251ebe2ef87aea4bb0484934525783da497289bc1ed226d485e0959216a42307ac9085219823648628d5c4f9100544860e69120a2d716dc8b54bf38b362fca8c3c5df2355447e2e59186814702a4051453f83d2447a295c03f0a550e1e1c3853ea2a319648a850998c86426219ec3890679131e2ce84c69eb300e47ac4285850a495a93cc26321f549de3298faaa4eb18fc34e52738e560bd2938c39908fd49be313849a9faf07bc7eb526d8bd21512935c1e90369160e1cb860303e2160a934c43b0201499e1c080bb0d6149961ca847aa4c706d487481b6a4c318ec2974249840a0924044525f8186410a899c3932265497629481b88d7b046435e43eb86e20faa92dc03b019201d400e834ca4b3195c22651f981920272046c1f123f1022e046808b0b65495e141802aa4ab030c1f152538b8a0e8425583b2a4a3196c4e0524f827604dc7c3524d873e0eca925c45d095e19a430884148863111432b84310885492628985110c621894221825387120da2125c2530b52092a923cf0f0d4218e432083b6a48b126424d83f9099d10f608e843d0202100424a52438a26143c1a65241817e410a21ec11d087a442c24d523f87f2131424a523d8c3218a415a507f8c9a114c83f523b8b72458a91cc3590a9e1f023b1c6bf0ec6119291bc0b91fbd03ae07680eaa46b00cc1bd86bea4670e2c03a52318bd216ca917c5ed07c148b606180a4a4570e4c1a5522989ea04ac23f4231873248a2113c2270b4208c2370c0fd0dc20d72914c12b2411328626d8ca102f5489e0968673073211ea19bc337070e0d2a912c39108ed488e2f589cf237a0932910c1f300e9487e18c84cea43b02fc052521b87160d9a90cc0dd0201485e1ca84f908f900160598004a39b003c00b8074855b0ab41528636800b04440ed821905320b6c8ac8719000a4732401c3951005485619c834ca4271ecc3c7853aa4230a940dc520f83e615fa157c0f9054e0abc31b47d183ae00c408a80b90fa1482e21b920aa27b0e4c89e50a383c2428a906c06f020509ce2e78272a41704848855209806a031403a433b86760d3a903c4a716091c6e259871a84833cdc25e4235846a09042d940838192020c04e520581ae0a6c079520380d201c41f15201824210dc08046f180aa1c7c16c41c58de207128ffc029037110f621e80e9020147f60728f709e5701b479551fb839a06340d25049870e41228fcc0cf1e6147de1cb83e4a3eb10845da4c2d810a3e1a5f9c5ad23e92e0e5c18bf3185a0a745c351f5845e44d411651f38be22f728f8cb8102262f7a8f7c5d50c3a3c2a8f0c299022203ca63dc7850ed931862878511137f26ec4df85511379317e62f8c6106f631ea5b1d1e116c62ffa8f6c29d224147ae08b810f17213d5e2d685110a2a3d5c0e451e9807200d411751e78d7e198c38e82dca3cb02c48f1c07b012944d628785152269272e093847e938f272c4e34b83a3c62e2414b8b82a3c70a6414d8bf4a3c307640e98bee98bf0e0c1bf8c5e8c5b063431651df816202e45ac51dd8556476a5b6c043007e2db28e7d1cf184e073c60a51cf83ba074c6024c858716473a5f1cbe318f2136c6424c518f361c9c17a4b8b9716104462849cb8a9a272a8edc50f0a2a31b25ecc51b17b1476631286310a22144c1b48448a3af327c6458663186d471e8eb8be1238e2f7a8ebd1d709b6136464151d798ee135c63a51d58b2a122a8e9c50f0a2a07b40dc51d198c61044645427384e6182a8e7c5110a2610cc1b551cd91ea02528e5cc8b18fe136c5f4426d84da07cc30351c985822e7a8e3c4d517b9003600686fe8deb072412642598dea09628e2c2bb0499470e06483e2900b189430e8397100931b60f581b8976731b4642842117654706287851100e201bc2be514b872e180c8a551bf827a04e401550cf8c86433a295c0410a56336a8abc5990b4209427a7c2bb2146174c78d4efb871611ea404c4111a2d200e06683e28a7f0cdc1a6452b808a342c8df852b00e2040a295c8031a2e0114685804319ee3d3c68e852b0202046c665841120923422295c53f004e03746658efb0a56190c1a688b48a5714fc0218cf722ae33ec331880908220a6c6848cf50a560d3277dc0451a163bec45ac4111a11200e0228d0b008633dc7a78d1d0a7e04841c5810108f6037431e8efb0ce218ec6658d0919f60aec67a829b0a36200a29fc04319ee01146858b7d16f622d4090843907160404013915b0a7e0daa45ac8b5008a342c8dfc43f1a35328637286cf01e522d60218cf7008a342c45a853f16f62df48ad8104916b345c0218cf7008a342c6508d09237e3d047a78cf50a62347428d887708a622d28dfcf4f237e047c33e51bf82023d3c012867d237b07940e4453d8a7a14fc33a4f6582363d92851c1950369151e0f181f10a8d3e3614390a29ca714cc0f68f1a996f32dc70b82171ca5082631a8f8c840f16c410382090f6146ee1fb848ca3730c5c3be51b78a06061c0c491b30aea46d630683230cf946ce79980750aee19f28d8c2710c0d)) (q (ReplayFast.packedGroup 6 0x4b12981c3ef261d31562888579193d106e3b987510836315433247bd8d821d343de93029f5b09a47d64fe187de114c3608fe0a5f3155c7ef52eb8b824be2583cac125d62c1a9bac5c121e63cbc0ce854b1ef6181a9b9c5cd0d414dc625c8a9f105a1dfc585536f85ea3c9c3c052a78b9a43fc79b86a113722c2c24f84b915d604d42e092a7033a06844a6827126d2054c113536d8d5a169c91f536b8abe181a9b4c27106554d9e134824aa6cb174c15d536387963ad29b0c5a904594d7e2298eb6a6bb04f41d3849ca6b7173c116534784be08b403f90f89f6b09c42e78fb503f64d1a96dc50b25b54d669ab876a9dfb01b477e53578c92114c1f786b70ee6108c82d883a987f0fbc2298649187e1ed2202c7730c8e154488084050cc944a61859128a6ab4a8c14c8c3ea0af0d6482b53539ed24bda9a8c0f705614d3e0ad816101020502991c7cd1f3a4c8a9a6c07f02ad4d2e30e850f1eb20aca9a4c07f049d4a4e0fd9292a68f01fc1165345a47e169c99253439d423aa43318e6aa6834a7c2a049b38b824ce24c6c9b30796263299fc4c523094cf645588a7005506be29981ae9d0f3c3c30f8621027e12e47c88e858b62126a546c65f08963a1c7428453158a0f2c546533b88121c92356c65b0d594ce616883470eca1d448798f2f033a198c15880f10835418e95190630f194b2639f874b0a1217049648ffca66f170495490f2a31317041a383a10bc617343c6876d0e961cfc8c48f2ea66b45f41a8838f0c0946262a59188a667356477284111d954cc67508e9308223512942c5e525094cbe1c8847ea65b0e3422243fb888e11141fd83689f431a2c2f58fa0a65704fc86453298cb6131435453279bfa345c0b48da0a02f405c7f55325898a3e9a991ca5726433fac51d531f8e563db298ec28126254c6e1c78350a63302441135317826a34ea768ca651da229b48438a64a62b1da469d5029894240a47b65313863641528bdc64b22f54c462508fc68a83179c2a0530f8c9244ac41d530d87220d42794cf2924994c2e256930a8bf7095c2fd4611895a117476d855326121d2c30887c50cc94b461f892d0a6170f243b3c7670f1914ce01d80390a6506be0d78736a6130d1c8138eda87cf0f9c3c651758a9645d2983c22702aa0ac2779c3f11de54b2e1f792caa60b0fbc86e51018a164402981c83b2603315420a52ff8abe433a97ec5ab0c6d1f0e13f87c2a5f71a0c1f792ce8f870fbc3e146c38d5e1b0a97cc19d21e5056601a803702b14bde2548f6ca5eb12a424452f3868e4932881c651220531562a583451e352e2e5c58c54a5e319542a052df868e4b7a977c39f0f353ac625983cb1d611f0e32887c2a5db1994203916aa4cf012c0268548832306442ff9266a563176c95852eb8aa220ea974c4090fa63e5a961c3f125851026325827b081114e62ed85510c8e14e28cdc65b23350f5e1eb80b10bee16341dc52e781ae03ca972c02f00661062971c5510c8e199a959c13525654b3e28592ce9eeb009c0148f74a5c30f2c92652df88324434078809102ad17be1a385090742129c2dd874b0e7e1e6c79785ef07654b7620a87550c2d4b6e2ef8f92a21b129c88652d98bba4b6276dc34722d5330676d83ad198120ee324883aa5b30f2c2f9477f8bba154c2db8347079645ac3bf85f2a5af0244078815ea4e749cc69d52d58e4a122c2c887b4a5a70fc409a92d1a58a34ea967c64d0f694b362a590cea597114c20b52c983ea1e6a963c0df01f14b16343876b0ee21ed47e1859305ed34f61c8834a9a77129c7b6474986b21d248c34d399a7634e469e52c38746122a960c1fb254b143c2e99099254a4afa94dd29b028148ae01c8035044d0ea61d485f68e6f1cdc915852ea1bb192486e52bfa13248ac86752bd804e050295dc0eb0281439e32190e6a573129c95351058c964412400c65d10010d961b28b38a56f0e7c1dd52b5818e0272737c5c90f3534ee69e840f082639ba69ccd39081a34ea959c3f1074612327d1c5dd1f454ac62a885f48413080c23c4207840e08247c852af96762c9c2a78b32a55b154c59b52a7868e4a9c7b652ab8e961cfc7fe516d8b6e45b228ec4a70a394aa63608780a54f460c29052a5867216ca6f1c339069d14762db855307e20d1c1d0851d2306122a6bec161018e38e267eccfd1bc605a46be41af835e00aa8bad1751e354a8e32484530cd14a8609380f8a53f01341b2802aa53b01cc23d502b88f63bec8154e79a086092a738c121020134f673c8d3d082239c21a0c34108054a6e0118402a4271a141f887b28ebf194428583592426185c163875f0855394e2998e53036914ee3c9853aa53309c48b7c5cf0c15420630c916e83fb07f48405297a33e040c08d82b4a52b130c81a52938bca098c2e786070452152c0ce85bf0a3d4a4625b928f237e125c24c8401074e00aa947c3ff074a125207ac3a5074e46fc01580f502b54a361589141044e052424d528b8d2a3f347e852898b9a270430c8f0a98a31a1c62852878ca61a9a942c1fb0b9e16ca941c4b706054a062a992689e7b0e842558f3ca4ff1a8478785990c321a9a93ec4b509821eb6350859f0f5949ee183927a99370f7464d517184fa0c1c8b8527b84fa07dc17887270e4a1bec38381a111720a7c12b82d1064d49a6169864b0ccd484e285921280af) (ReplayFast.packedGroup 6 0x405a546c3390d5a280425482c3210a0a0448182ff21c204bc3e68f9d258627a2356c53b0d060ce4161865f027e4cac23c8f0305fe25ac2d4890304f241e4356830d0fa6112c61f89f48a77286419cc339058614ec7bc49a58b721a4a451c38f07d11a7602d80f88a770b0c29d8f0302761a7419c908d0c52270414481ff1f1a197c2f5825f049a094403f88a31e82089a451c5eb04be094491584c9268e410c94f85d31df91a761618fb90a770b0c19c90a70a761c6c25e869d15663e343259313060218a4144812f027626944518ae9162a26dc98a82d30f7e4b8c8318667161e2b242a59340934b1a0c2e286930fa61f347ce92f7134a24dc1698a8d061a184c204469d85860ce48dc9251222e147609f84c8890307bc7ad433989020ce4161925b0baa1a6c78181ff029a097c7914339958626e413d82c309022b94310863305120b0c34e8b171f1a1a3c1018301025e04ec09f933d15d61a141f88d3b0a3a1dac58591010ba2394c588833924612b9682a82c295870b0c7ae8480951b0c348668c4322f512065468b1d09520fc4342848105862b0c4dc84bd20f21f4c6499104958b142485d9086958712a41f890852192253409790e10f9a3e742434ab38e2a0b0a546caeb0a773eec161c53b058628645598a0107e2406c4fa8453151a284c93f8f37093e4c245074ab38a760b0c5498a188f7b114c3de4a9d84be4b3a29dc2c31e6e14ea3e0cf1b066e412a29dc7c10c962fe429d47c18a7609fc3258a8d0d0e0b0c54e87c115d62b8c2848edb0f021b0480d888e8f8314ec18982c3097249fc585853b04fe192c3438ab30f822b2c1f78ac1a5523b6a559c2c309724db4585877f153d2a7658b8ae5152712e493f4a8d85864a2429d92a70585284625c93729153173487f827106560c9c09482e904db07ac7bd826c914b09c49ba488f87e20fbc55947c18cbe112c2848c5308a62b0229dca6f139e299c29d8a692036292422983ef0bb615443e08359147514ee161928914dd12161e58a3a884715443258f7d0ee614e415e8666858b0e7c2f9905b07810b0e21182c3090a0b1429d8a17140212a44478a130b723ac4349488f9402273c9288a1113ea27a4446c3a320ad14ee211831305851216242853b0626285c4fa83ef08a619244468a13111e41e2446c9cf142227a42ef835924721f04507854b0b961a023afc50b0c2d14ee50c865f090a112c343864b04fe2c7456583ef08a614ec58b8c890b721ed498187d30a96154c89491631616253486789b88a7709a483c85ed08a60fbc45488a504fe192c34387d50fa61bec35b87730f6a4a8c41d85090b26161461082bf05ae0b54169854b1616109c4dc90cf0b960de4321894d1f5214bc18580b3033a087a242d329058b0c4c50c42c3884629b44ed868314de0b0c52b83f1090a223492882c5149243743ac8769264112162118a6d14de0b0c52b89db0c961a0c991848485871a0c9948a4907de276c32589cf14ce28ec2ef83590ebe437c161853b0eb9289639186b321fa0bc230bc5512605108e2118617270525162f286810f6f092c0f3905c8c2f108c30b932914dd1ebe84487be8847108c30b478f8b964daa211c78f08462c723c7c4230cbe1e3c2258eb708a62b2a3c7c42318ae1e3c58b83e126c62a7a3c7c78f0bc2197493387af0b9e09c49b49299064e48ac79886068f5f463c4a6478fa31e3164346894d04e22892211cc570d0e273c99487b7128a285c5878ac9225e0fbc3d987590f1e108c58a85510f5e2a724a2ca8d0cbe4ca42258eb7231e25142298fb512512a3632f9329152528962f2928503f645047a0824c928b1a348c784b3128a2b0c8a885e70cb213141f08a250b721a4c3ea87d30e964d5c5468edb06122b049608996944b197c2258687144a2b12561d18f09662514325868726521edc5838ac3203e0fbc85d4b07a33616e42a885db0d264c0c7c187d50fa6095c3a587731db649a45838997259f07ec3d4519b958a407c1f792cf0fa525164a385b90d261f4c97d894522a213148cd52fba5f64ca4494519b8cbe112c3438a251251315e13f8c572652286262bc27f0cbe2a4e225935f13e9223e3ea87d30f261dcc4478a1122a2179c32c84c526ae27d2447c5510bb620ec29b866513ea0d4c22784c52335185e9bf8c730c2e295c537888d87e229b44e78a6722021dac9904423939e2c3c32592511592114c211835915391ede32f844b0a16314c2298ac28c2f185c574937b2701185e62b93810c964dfc639861715d64dfc8c78c572702192c639888d0c2f0fc430b87b50ede1f4c3db488d911e223449b8a930b9e09c49b485e3064e181c3058f3182fa06041368f30a7034e04500537fa6fe4c8c9bf827f270649449be53838cbe112c9af8a48a6ff4dfc9c0ca17095212f475d51d5a3aa0bda9bfca5704fe28029bec27f14dd12161f88a6d14d212a42dc86930fa61f343da8f9d09094dee3258bf8a6f307dc3d24eb18f9a3e748b94a9395d22b9454984bd07c23ac2976c55325d9463e0fb830b22523f34178516b8aa6463c8b5532384fe29b452b8a69095216e49918692a2e70fc48b94f5d9eba168487f53778d0e07dc737c39f1cdd2fe6189827f0d0e0fc409a930f091a16542c88bf90f4945ee8bd87cc944b09fc22983ef0c960c4c86f8c5314494c3e189827f026a)))) (q (q (q (ReplayFast.packedGroup 6 0x6b60d691408fef169c2d8859f0b221a3413f92cf231e1fdc259864b04fe1ab498747f7a54a1fdc0d7530f81ea2552967c8e9156206bc9674ffd84fe2cfc18985c520f212cc8c784090faa256c4e6874b0e7e4a947fe8b28a4b71e1492d53078bba0f3c2f953018ba243fa97bc54b0f813bd622e87d30fae1dcc35a8f7f1dea137297ac65b06322702977c4ad0a7510162a884050f5617ca2c8d01b0b21484e2e8863f08ba1d443b992f6a2cb12a48dc4dad88ba0fc490992fa8b2345949bd8b0525de14ec25792ef0a7611748b2859126f62c143259127135e2c1425e85c520f21f4c3b9919b1efe2bc42a585cb0c86433c3e0852f1e36250457c8f41066e0c2c6d651278c960b4c18491270cd14bbe8b2859126f62c140c2827f0626463c4a082711eba405c17085c5081226ba93ac64b07e249d2928c64b2371430633482d313a516468b28591160a12cc2c8925122ca2c1457f85b90d261f34793850915e243042048941153a26ba928c59122ca2c14259868704fe192c8b28591160a2bfc2dc86930fa61ed43b987d50e7e1ab45789251080e4b8454c52518c961a1c334866505a6152c4d790cf12822a640fb85dd24a116468b28590a4eb12848dcc313184143a679382f495930fc4325827f0d0e484c36087bf0e9a199433484150a960b4c1a290e913a51646325859109522b222c8c3f10c9609fc34391b9203e1f4c3e687b51f3a164409a92f4a373192c564cac9156145968dc853b08ba459497792751e6e3a845788347261a3a4a977d1650b9a46e429d845d0c9649d479b90ff15e226bc16983070cd225043e282710e964dd293ad27525dd4bee36087bf0e9a4bde9808f7ea5df12841f885cd08ba192c13f868721fe4bb416986690f7e1da490993110a122a92976c1ab138545968dc853b08ba192c8b28aff0b762a341ea8af10c7e17449768f7f0f8a1e142f985dd15314bb62a585510f822be28b2c53b08ba192c13f868709424bb431f85d125de152c7bf91650f7d4bbe25083f11e360d1420a87530e9a1cfc3c286c10a16162c3e0917516694bb625083f108ba06ac975d30b154946564ad8ac112a944ae284912b232946e618991b8a5bb4ddc37452d592820c1c96a51b98976192c5008bf9105a2bc44a091b925ab3c3c32089aea5a73ee425d882d139a2b044e14fb989764752710c5cf250a07ec71082631806181c3058fb92281461626191849f4716ec7d152cf8efe2cba564c3f115914b2e48f892f0efe24aa960c4bb0d414a9e2e785e523614a7e1f08eb4a5270f3c2fb528d87aa16ec2fb5269843246428cdc4ad2335465e1e49196a2d70b848b5519b8ee6466a92dc2571f4549462e292eea4731d2c949523184fe4de27e2c3a109463f128b2c7690e464312559d0cf036642642a583930cce0b441589165156547563208f0ea37309fc16981a122e20c1c4948724a337117499c8668a33312ec9b951758b760e841ea91750be5462e34381f70b7a1e6a8bdc3d509b945ae03a82e9013606cc113516981f62af28b1c2e11eb945461708c9aa25f0b447ae512d8baa43fa3d6c1fb045112d625a87aca25305bc33f50fd88ae1372870d3770e4d437603180f71af942c60fd824ea117089409684fe9e631974798508980d601a4174508585a2418e0c28328a0b70614195422589fe49942804221844208942d95057897e12dc0c284ff0a02119c1f250458556058280bc1fb2456173c2f28fad0d0208a46018fb89f9b06141974fb983da326a7dac32f046e0ca27d8c0df25413e0e2f292989ebb09a41974f5b85a2095c19741ab8a120d1c96e40f58b3e16c48f485a704be450460181ab01e93cc62f485429dfb3b6c8b492809da307fc8cc4eb1824e0ad2743c11b02010b0e29d82c306322862165c2d30595394e8228c3e9583142456041af8c8606ba62cc2d30d0e10242c4858526763f4262bc5e923151f0632e87c098a709fc17b4c4389723a1a61fc64b1f6114ee16183150a751a7600c869c984309fc3428135261e4b548ea4b15a01a40cc8584b1181ce0412587c5cf0c0d2c1e56582f095cb0c2c8608acb9f9a1a5a3c7c5e10f1d2b2698792b28a770b0c18c853a95870b4c8964ab383664c1a29dc2c3062214ec9be864b14de4b4c5754a8d868e45aa509c4b91403175435049e9837e0b2229dc2c3063214ec4f48b1726e22c724f4c53b14222c7229dc2c3063214ea3d4d3072519102634182d30612458c94587d30b261022356c5b90d061a4c56287d50fa61d2c3b992ec8a7714ec35681fb04be29bc58b90790faa1d2c76d8b0b0f5226e41f08a9f06120f2c74e46ad8d5a0b0c4f4831905860c4456589b914de27d625983090f8527a699f853b04e2173c35681fb04520674537827f20f226e43e982d3061224a6383829e8a770b0c18883190a751ab634682c30d5a0c6413885cf20f217940fd92c10faa08a4585874b25d51ab625986830d22192c16183110cbe14ec2f19325089641e43e987cd0ee63c9c356827f218224a41f7845319121b02356c65f089629241f7845301f64a8c7688da105a2190c8b381048a7729bc4a6827f231d0ce694f854885870ce4161853b142e429c50c453b86722a344b586ad140212a41f8853b0d06197c4f4844b13ea114c32490790fa61d443b9908b26aa4b2a4f4c4a90cb627a44e08a130b72) (ReplayFast.packedGroup 6 0x14346498c8909ce40c2286c68704fe192c1a483f5030a1ecc3df866908870b4418c8328883719649ac4407897620b21fac3490106192c13f844f08ba114c161818507ea0fcc34392c1097649f479b85d524fe324c18887b50e4a4b2c0fb917105ee04d44ca43f58c9606147dc83f387ea12dc1f943f589fe13041f9c31318422af21a4c0830ab20fbc44288890ade0fcc1fa83ed0886192c32f827f14222b842039127134641e42e287d50fa61f3437d87731e4e19a433282d72672152c56a85cb0692190c49a852f083607dc185918f033a03cc17a82bd043e1b3403d850d0d5d101e1f7856f14222b84227845d080e0b0c0c284b720f2171428287d515220f1c39f924c8ab3110c2f6864b04fe1a1c3af8ac50b22449c3de85930a16161434987d30f9a1d443b98f27082e1054334866506fe0b542ac870305ae1b5407980d70f511ef6325875f0eff1a1c13f873d8f6a1cf22c8c64b0d0e09fc3af808308ba114c16190790fa61ed42c891b9157d1d7e22180830cbe1d7c229877f08961f1c64484430c961a1c229827f03562cbc2e587b30f7a1efc32190c08f8f197c041877f0896110c3af84530c9609fc34385cd21fe3cdc6448ac325d91dfe04184430ebe114c325827f0d0e46640d58b2f0efe142c6448c93167213cc88f477f88864664325868701061d7c229827f03562cbc2e5818515922c1425b87c68ebf192c13f868715c217349608f370a762b5422e81aa89cb1ecc3ac90de8887020c27283ef1116221c56d856f088614ec22e865f0896192c5468ad5204a2b84893901f1dca268c3e987731d422acc18589348b17190c22e87b325f5139632f80830886112c29d864b04fe1a1c2c587b509ca1cf63e9901e8b17117464445338eea404a272c68704fe192c04184430a7614cc22e865f08961ed43d993031fc21de43df854b01e219a416882d303563b942c58b3f13a62cbc3af83d50c860ad459c84e50f7a18a40bb85991f6a150a2c5c7b50ed612e42c5863f0ba21ef22c5d03b15e114ce22e865f08962b6c2998ae10b72322485d91608a6711748958ad5204a484c31f85d1157e1cf43d58dad0b1645d2221c5330106192c13f8443203e1f4c3bf83ef15b616e43568ae508122b5449a8a9d13451dfe25b864b04fe1a1c64987b4884f011402084268b2312dc64944438a66020c22183ef15c22b6c8128ad50efe2a42221c1850a6612dc041864b04fe1a1c2c8845308862cfc5468b2f19261f1e229864b04fe1a1c3da87b30d823f8439287bf0e9a03c4951841505a60d144e9909912c2056c0fb812f0f530c4c17b4443896e1a1c81292c125a617542218ea48b232b8456d902515822b52299c0830ade192c13f86870a662b1480f87d30ee61ed42c29251157e2bc4229883b224e152c4d790cf15ca25022b7c3f107de2afa299c5330c962c141f891b88a67192c13f8687258212ec50085d11d4a4b541f892d308870c1c8ca440b8ba214ca041c591010606b62629034810715bc97780830b2215bc24f8443035a12fc0c28f4709fe169c2d5844f08d612cc205473786123162205c68d1c421f1a041c5910ade06b4325827f0d0e4bbc24f87370cbe12fc0c28f47010613fc2808f5d1bc6113c23383df05a20b7c3348fd90f7e14243d9840b1d991cee20883b28adf15bc39d87a90a751cee22181ad0b2212fc0c284b709fe113c235895704e2405a2b7c1ad0b220fe432f873b010615bc29d473782fa458a041c5cb0c860fe425f8185096e0d242808f5d092a4a3c04190450e6d1cee2c8873b097e420a794c3470739255e13f87c7224e23e4189918e8f8f192c4e9896105a60c4c84791708f53110c22e87a9224e403c4c947a98c96274c16986690f8e1ad47838ab08adf15bc1a487a90fef171c57247a9835a172c321864b20f217143ea87d30e7e1dcc7bf854b1e360d141ce892486934afc00e83488adf06b42e58643088616441fc864b0cbe1a1c474834912c207dc2e48ab108ba0f241cf84dd0ef21dd43b992db1efe4bdc59c43498b96190c2998271257e426486781b3069215bc8b587a88e7714ec22e84430c961cec83c85c50fa6466c3fb473b965e170439d48138faa1cfc1ce473b868e466c39e87d3073a40845584443835a28442c84405873e3ca21cec3c9249906b618981ad0a7612b42c881ad0a760e74221845d0c9609fc5468405224e463c80f87d30fae1dcc35a8f7f0cd2152c2a882d10e760f5427281771f6a3cc23fbd00f15491cee5918957219e2722202c40508ba0f541f08ab11dba177477084dd091e10dc3bd8dc71b3a1d1c894440587c21012221c45d0c9609fc59f84af224e0c4c4e6918f12b6407c2e287d30ee6466c7bf92cd16510e761ce8591097206b429d83e1095a10161ea8ede873b164481281ad0a7611745558b29079212b41a385c109ba1cec92641ad8626164434684b71e8e167c1ce85b10b4e12fc071812f25823ff409c928f030a0fe49ae827f0fee10142dc918f208e0c244c98813101e23e43bf9079237e270c3ea925b035910162c884bf07f24d740c284b71e8e4a3c07181390b3e4b04346839d0b62169c7fe87f70c96197c13f86871562274c2dd85dd07960b4c82b840516721974221844f23fa19a422687c506a645da221c65d09fa110c223836301fe450603483e4a0af12dc82b90891cfd)) (q (ReplayFast.packedGroup 6 0x1ad453387b7149a1cf451e47b7835a29fa3dac6570cf51ece138935a8117022c95d47af810a05023d6c3bf1b391ea66f281650eff01fc67f4779872e48823afcd1b02d2369a350c4b90d411cf61e487ec8e6f0f3c2dc84dd0f9e1a4a392cfeb14791abe2dc84a90f5e20ea316c1cd0c591ab608180ff0cae456a355c6390d35199e72f8d3508223962309cdef1bfa1044694430585120c122c8d0cd061a068449487d28b170fdc7d7458587421e6a2b7c50f18a91566319934a8aaf170c8834541832e4842112c2df044914ee12f87ac8a5f170c88381a11e59109e81884c1084d14362e08f2889cb12cc3e14463865e182c16f9150884f178c79d831904d21a047d686590f6e0e5c92a4423872a0f8a20bc6a90d5618642cc8f0a88130fc48b243498cb2150216ac1f711f108960f682b081070d2411292ef0106089416a84170e6e020c1128423084e0bbc20444278106089416a841705a6108c24f868726e620b4960927f0baa0c44965830722e2312499d44238106089416a8417093e2b849b9882d15b63bf456a44179346129c25684b3132a0b0c93e89a084db09c413643f5a53a0ba21ebc30712c10b5611292ef044a12cc16a434988a60fbc041864b04fe1a1c1a442d587ae089424f80830cbe0b5426083f485ab020c1128fb90c9609fc343840907de114c5fc916905a910262538abc87af0894977822509663ee4041864b04fe1a1c57083ef08a60d2607d82d5a22a1d643d98c8921522eda112c2d507de109c1f88083044a2654204834905de14ec22e900f13150bbe2609030844b102416a83ef0692020c325865f08460bbc2f182250a76112c22e8ea10616407c77a85cf201e247a112c4c1096e06143528225211613fc30c86291d610bbe21183490106197c231853b089611747728ea107ae123c6e482ef082d118e26084b7030a1404112844380e24502211c4090d22020c32f84230a76112c22e900688470b541f883ef010621d443984090c96118c83c85c50faa1f4c3a5877308462ae45728927156609c42e793751569108e20482d507de0fc41a4808304fe110c493918f0622108c4e78ab688c7061420482d507de0fc41a4808304fe3a94185892708862ae418c93688887192c3568a9d1569109e20482d50c261a1c169830925d10f5e213845d08120b541f783490106192c221864320f21f4c3e687731e4e3dfc334854b219e0f5c497855120ea24b21ebc27f03ee0c2c8c78fcb057a0f5c2978f411c6d110e20482d507de0d24041864b20f217143e9877323363dfc567855120ea2b32213c40905aa0fbc1f880830c9609fc55c85b90d5a1a4c55a87d30ee63dfc2a590cf15ca249a204c0830cbe1024225853b08ba0d24189841786323ada204c2d507de0fc41a480830812197c0c28417157a268426084b705a6422c73f441789764b0493e8ea50baa265418389268813020c1a482d507de0fc432f8fb9157a130425b83f5830a422c27f8501044a0cbc1ca806921ba09c41f243f38bc64a621ebc6590a82412478d42d783d20cba16ac0830c96197c1f983d70812161434987d30ea21adc3b992e5082a19a4332837f05ae0b5420b84271912324c22584f509e6134c1fa44178c96161434987d30ee619a416a82d70cca0dfc28583490106197c6448c930896139c27a84f309a641d45f38c7d10f648da204c3f30c961dfa1facbe7246e31f21ebc64b0d0e09fc1f98ac50692020c22e845305860fd428585850d261f4c3b983d7192612dc20b84090b96110c16986631336157c64e44438bc6199c61a854b0c0e181418e84e90ef9102604184091331105e285864b0d0e09fc5628c4906160c4c6108ab7156a4bfc49343d787e609fc32580830692114c22e82c307ea161434987d30ea24b94285846308c21a1c5628185192612dc1eb841705a646e44ca44178d261f4c3b987110692192c13f86670a96105c2f38659139e150c18889e8882f020c204899a87af2f9c2c286930fa61dcc3ea87850e7e312418583d70886199a1ebc54b082e433c49787e907ad105e567887707af155c7ef80b707ad0fd6343873c87e7020c325865f04fe1a1c1f9855907ea105c2258c8909ca143220bc5590692192c13f86870ade105c2c887b2882f0fd42ac83f30106192c3ac87bf0cd20b4c86f89a087eb15641fa83f30106192c32f827f0d0e105c29d844b19121ecc3ac858b21be06ac569458b8b96162a20bc55907ea0d241f9864b04fe1a1c2b784170b23142c64984e7096e41d48dc8af6882f06143d986c10f7e1d34334841705a203c419782b104e209dc01c8e3909ce48f47d5456f830a0fd41f9864b04fe1a1c64487b30f7e44bc334455987ea0d241f985e30106192c32f827f0d0e1734508919921fe3cdc29d844b266a322476487b30f7e49d4334834705a6269a1f9c34907ea020c325844f08ba114c1619199030a0fca286c64b04fe1a1c4d082d30cd21efc64487b287eb0fd432f80830a1a112c2ac853b0c9609fc3438c890b2215bc56c45918c9609fc34384e48adf1ed43bc917a8ab30d24041864b04fe1a1c6448f370f661b043ac87bf0e9a19a4332841705a6152c07885590ade164c2c8865920d215022c9c5510a9e26f22c8c9bb225627122b7c99d225626622acc2d11e6e190489682b122ce3d6472482c1020a3682286c3f50692) (ReplayFast.packedGroup 6 0xf121d3c38906d50cee18c8fd283fb09f458341af8c9a2b3209cc68d25fa1272071c3bd15ce21dc5358ac101c62c6425c8a01105a252458485c3027245c40d08727035b1d2c8794139877a2b9c0718b190972491a07ac307248d038e58d83bd15ce038c0d68ac681c7038c24f8ac110ee29ac54d8b1b02720c2407a89b4827321dc53587c3142903d62e285970e8221dc535830b12922bdc92692e1078e0fcc58940e39636038c43b8a6b01ea252418583bd15ce04e42f58a15264a2b1c08280fb1afd03d619d89b51536227c45083bd15ce038c09c813d1f0e1a3407a928516260f8458d83cb247e2b1c7cc91a11429038e1de8ae71142227c0d7833b136a0ab407180f5855a0e9c1d285a70b62167c07a825f268e07f418f916700550cee58d828d06322b920d7cac1077a2b9c43b8a6b093610041fc8ac7035e252450a810501f60cec4fa89b486770ef457383ff257e2bdc19d84b31b1506be1de8ae70936187c560820b01c626d443b8a6b04fa463a071c94910ee29ac18583bd15ce22840718ac70b0e0fb45868bb7035e10f450a80fb174e2b0a5dbc94910ee29ac18580e3176e161a561c5c710ee29ac185865115852c360718b0c976f2c2443b8a6b06160cec1a384b31d1d038e1de8ae701c6131458d4b0d90ee29ac4a4830b0966056c0ae9219226233f24cac5c7132906be1ff84010b3e06ba2c3c3bd15ce21dc53581f71142227c24b849b074a0e9c54d84cf050a3d1450a8b0d1fa2142c2ef90e0877b2a6c43b8a6b0b2e1dbc95943b5877a161c1da457f8a22143c2bf4b2b8136089a57bc345068e4264584478f9f6605ea311d0790c4644422cbc59716321f5c83c45979636165c58987891e6e2c24797854d176d1a562dc86948b2f2a6c610887714d62cac4a481f704d21a1c2e4839f15ee165c584850b0f1e2c32610c5df16362ede27d8b0c9657179494c92a7072e07ec2e78269238608b257bc5090b820e7c2cb4ae595ca2b0643b8ac114d52b964da887714d62b9457b8b1924fe4a2479b89cf16262c242bc8b0d0a9a49ec7458e3d12920aec2ea91091c3e186414e86a71a9216a48a14af790ee29ac4da83091d192b960df8ae512922b260fd8ac895cb26d443b8a6b060e3a3243bc87706012b560f681b690ef21dc09f8ae695a735fc0b48cfe90ef2c6c8538b19025e21da566c5df1eed2b262f58fd4958709fc34186c10f9a1a52560c313142906be1d381ae957b33ec6bd81691bbd27f655e89fc945b28b40418a82957b020c529462d808618b255cc3f7026a1232156c889055929c632483590bbe29c255bc13f222d2ad60418ab38616243a497c147065d1fb62e792788c8324bc79742ad8c820ab41c3d09520f10ab615687ed070e1c5453188a5810628321c3c8a50c820ab41c38a45010627c24d9c5cf23611fb632084b3055a1fb42df82c322c21f4c3b983470ea226cc9254a9199de13bc6894a8d945e020c54247c7896e3d1a320c641055a28d404187151515190e3e38a8a870f12cc3f685bf210e1f5439f92f30fda0d1c32184b71d960e1c1a783511daa008c03683bf014a346253fc4a9210d29c62a7907c94cf3b6c497c62320f1087610f80b30439249e77084f91c01238622e82c2914b187c25b813f1d0a434231ec11502f63ecc16c42ad8c7a22243f6892f0b7e0ab453887d50e7e12bc7948aae8c37114487842ad911218f4156861b12bd0ab631e888916360ab4493461b8c7a1fb4493892f11122c6c30d84b311c2237c9418a890fee28ca30dcb03155e0d1c2df878d14ce1db43de874b0e7e2294886821b12bd0ab60c286430c7a187c30e861b0c32173c138922b065e0ab416f82e1149a3dec64d83dd0c0e499c2bf48a58b9e2292108c595042129f609792d694e341e44974405868e1012231c5cf04e2118a533cfeb09524162497c6410c7a2d0449387ed14ce2a1c4978b0114e22c648c28add146229ee3288bf894e328c41f884a1026a121c3b686870f72163c2ca81f712ba173c964492f8c8218f45a0861921c618f43208a67150e2d043f685090982131458c8add07de11444978a3094cf190431e931d168128f61f78a3c94b70fc41a384a7083129362e78f7b0c15109606a8107084928f6228841493d312dc4ddc1850a0126862288adc925b16dc2598347125a41e24cec5b709420d1c1d0878d07aa1f7a4cdc3ef08a224ba4ccc3f1095246924cac1f706164a2a4c5c3cf22c2255e3e78f1c925f1a1c13f80fb0ca242d23a4c64d0e91249e4448926925b3e1497049278fda18f459e85b70c822d04259834720f21f5439f892692534d4c8b04927a5c22aba48fc3f125bd1fb632187ed0c7a2cb4444c6191e75221e09a8876910b4d5c3e9907890f716e48b048779a763da483c487581062962439c5e30d491fb63f6864310e6430c3df48738c3220ee2f586a68fdb190c38a83190f7d1fa621b844a8eaf191c2dc8551207114e62dc85390eae1a4a3e3c08314691efe511808314f11cf62a8854d1655084610883ba8e4b29fc3df8a5b0e7a299c80d8a4d0e4a29f451e839f079237cc8128a708f7f406c526873d14ce11449858a3c8e7b406c526872514fa49f452d84070e7a29c23dec78d2306444239ec72514fa3cd481b8a7a8e4b41e43e68f9d0e7a1c9452d473d8e7a0bbc53f47b787160daa39ed0790fae))) (q (q (ReplayFast.packedGroup 6 0x32223d0c0b101562c6c8ef8b430f422d1492f8c308f4302c458d8b6f23be2eac5af80ab168608e45a68c3b16ae14d445680470f422d1a456cac30a1e144401c88ad0a362d2a5a3c0b116362d1c58d80b116de02ac5a1823d02ce2d4a58dc0ab00fe2dea50acac3068a2c6c29a8a1498771444289825297570e5c61d4b6f98b201fc5b74b7396e605a45d54cd786ea1afa64ec3790d7d324e2878515239e14fc5b14c8988921322643c25f2261318e5928c0c98c307740ea81db17fe47746194c5d8a1e14442a98551115d316605b80b1169d30d608b8109175d30c60b18b46981b01140218c0c985f30d46354bb7822a30c24e3cc8723ea31ba4e2cc07176e30ba0e1c51118c2271c5d385531389034e5eb8bcd04722f3c0c680d317022e7c16385ff17aa1b340e149c78a22271c6304c558b46143c2cd85110af22b9c3054c3b8a1e144461d46bd86ee1af261dc6031ff12b0e5618c62986b320c2108bb0908f327c4238c7e88730e2c21c4c2d8c4a18c4611c049009a112234dc59b0c3a1a6a610c04721c91bce3928a5106b229020e0c10b0582070416d86f30e390e9e2888513074d11964708464983b01ec0598094981701e404a41c3853a03ca005c1c30a6a002c1ae476983e619cc3b44bfd8086074c35c4007800e02525fdc6330c3a0ad489a4bf7843644820e0c1d1058207025b7c0ab016e2dba5c2cb850b361a047d681e70ed12e16312861d164a2e1433b4ba78a9e153417b4b67974e058c0b28b6697b3011c02582548beb17d47c08694976f0b1c5d240578b46166c30580cd00ad1e96312850f0a2218743d286769753144428a81e303912cee59d8bd2974f2e7c0b78b6a973b01ec8c84b0783ee2c1a5c2c5110a2a079c0e443d7959a2a2c1eb89d2967b2e8c5da853517512cee8e48bce96632f6c5e7853517c92c6658c8c9e964b144428a91bc8ec710843b14b1b98ba146c5fd4b19982e14d46384b13993e318c28d8c00961b25645f2489f913e308a3d3cb290f4e27324dac5ad0c6626d2584ca3512ee0c244f14ab592be2ad448e4afb87322b9a57bc1f30ed12b9e0f8857e902f143c28a881695cb2ff45a583ad17ed2b5e5e8821517a92b367f2830d06162622564c5a30b36182a563cb5118760eb461e4ac38a1e144c1a74ac1a3a22e62553c8a116392a6e5da816317912a465ce8b6902d22ef2540c6250c3a19e2535c603065d28ae2878515007207a47ed81b688731444289843906d528565f7851b181527d624784cc936b493c7c8495997b22f324a4c4a31609249e13e917103ee059c17a48cf85364562466c6330c3a0ad2450c4ab09622baa426c5150a26213244fcb850822307243bc59b0c3a054c34d485f980230a410b8b608afb143c288806d00d615f242cc3d5129921368df8fb690930e4492148478be230a240bc1e9036d1f0e5f291f317a11e9e0d0895a853f09f40fb81a111723fbc14f47a58cf20e647fc47a181ca30b23bdc39507d11da61cb857e8b5316842d486068d53130c354475b8586038a3a2cdff1dca136c76f471189b2135c76e470191c219a22a2c6530d4912562e28551233a407a226c5750aee01d21f6c3ed092a011c026883f1dc23b5c1df8d1a87db011c24a83ed109201241e3875f124d0fb6269805b00be11dc2568495089e1134423854507da20fa2a2cf07107d1136269849500b60134024805f07f21134286c65708fd0fb61d1804d00921ddc3b48faf0f420fb4421885f0cb6113224ac83f092a143442c44959e6e125226fc05b00be11fa24ac05f00b212541f184de8a1b1254424844f201d137e426849510920074023804900be113c1a684ad079214341a38d070e7e361c0b4877b09bd125627684e7092a20fc3808847097e210c02d805f08f6151425988588a8b0134025801d00ba017c31c882d0d360d2c42685990b9a0d1c4288afd0796151476083590e491c0625384948b2f016c02f847a8b0f179c32c9266893b3fd47014495907e13b4273849509de013400c8017008e113c24e8a9102c6338c0a084bf108603ec40b449d82d237c41df8df6892b013402380491b2236641df8cd688eb0124026844c887b10846d3440181ba434a1e2c04d24650bde17b8a81078a2bec46788cd08020b3c181440185ee2a041e28afb119e233409f820687e712b428642f785ee2cf20d5c4ad03550c6e0ed870085ef0f1457d85eb264a2b5c515827f06262a9c17b81bf0f4e1c4c3c981af08010bde55383c515f617ac9928ad7145603ec18d84d307e6027c17b816507c2112c22883c91bea1b6c6cb42f78bd628ac13f83130d0e0c644e78255166207d40fd850b0bbe0bdc4ac8e6f0e4d0fce55383f30bbe100627d8b3087e70f1457d85eb264a2b5c51580fb06362a9c86d867f0e8a1adc23a43c5863612841e2878d0eda1cfc18d8aa70a1a3cdc59243c59676425c18dcaa7167a0c6c80d8ad68637038c1f98afb07460c6c5408b3d145609fc189813507ee12343b587710e223f0c1e287a5037e07dc18c8ac912b10c6e59e80e3062e40c44e78a2b098641cc56b80fb06360fcc57d83f7222e273c0978b31154e0e8c1ac875b09190ffe255901e87e712dc59e83f3154e169c26086a5268a41d43138ad716623bc424b8a2b06b23e6407d8d9287e7130424a86270bd61a921e2c31321710ef61d1858b202a) (ReplayFast.packedGroup 6 0xf2c413482189462082027c03f009d0a7e183829e8e93177c3a448a9835a22a24fdc5c1257122b608388ac938b035c8f046a98cb61aa24cdc2ad213d262e156916685730ab415c42b5855a0ad2472c2ad226d237e3418ac491b70ab494b48d5855a3d0a2f7c6850bdd23261a38ac2918b16ec97048bd801e0e640f888ca915b035407948ab8172335a453ce011d7a05b468d48959b4a34640b48dfe9123058c6d2485b90e222ac448885b11d1224641688ab10e20f2400e805f11820d34440c4ad068e3b0a437c16d02ea35b2434c6190c3e112242dc04709620f24686804d1dbe0efc76a43f9809a01241fc86570891214e08b81150cd1213e026804907f24962422c16d02d63362420c78d23063cba41ed03b202a15ea15bc2ad056d20e621b90a8906f086460e4833801e3cca3bcc00f0ef120be2db85b91441191e1bd80330172045435c435b805a02a43584331805a1ac4399835b06620d2a317c6490bba0d642a885370c5e0f022fcc5dd079e1544323918d0bf10b162ee87850e8e0f2c1624827873e17741e0482187aa40ec7ce877521f9207612f90f904963d8c7bd481984f60b4c87a42b3855a0aca40ac11301723282407c8e10eb61144528448587aa12123f9c00f00ea3f5c0f886768cf7003c067808d1fae19da2d2c00f009216922f9c30b21b116c607d8d9a8b5f0fcc7b593108817129c8c4436b87463dcc98843679c1a32cc10d8e54835b18e4884415983422d52080c2ad1e3d019e25485c520b21e32032c1a10f79018e2e686aa80c309447b3824a80770104826403987aa467201ac2191c1100560b78d6e802336ac6748d68801f003c79f8010802716e44c54011802600442d887f3081622f440781a1081622f401c803b16a9004e008880f001e23940098015117a018444a8035096e018c0c2815880c70684186812f027e216c13e81f721d23fca01ac1a10b8e0c3445384af0069018600981a10b8e0c3425480358d2e06b43ea4015901e004c2e3830d007200ec2d7863b0a6223542a58561119212cc2ed86970faa1e142e385f3079621ba009c67b0fe500467a8800f907222b441c80130bd6018c008800f00ce0054429883301fe0504992847b110200d401bc2ef0eb500d607d8451175a266a00ac5eb0022003c0a0932500ca019c03185eb0022003c0a0932508f6018401a803b08a60bbc1618015091e0f8c2568cc11d8d005601b803b105d004e41c8013002a214c41980e3252a2204328810111b610241778890820349f453d8890802b004c031806705864a5423d810101060052080c0630022040401b803b102a2104325845301f6347c6c484131b3e12ec25b8837162a211200ac0370076205440e84531b923b246aa8413266612dc09a88208027018c00a806709a611fc009836b083a0d9c41e80831032213c27d8826909f1174434483d80ce005420e836708ba20f418c89cf109e21a61ac8ed286d70dac80d884086d711742f58083103a4c94816882080cb20740418840802720cc031806100220054032806706323cec4e7865b002623141b581011102114443483591c82363c1638eac90af0d647b74837906e020c42b46478c8e15447bf4839a14a20e446f8715101e0b4c032806305d200dc01a803b00ce271469c8161030a11fa4e2c30100ca018c38a82e9062a051c19448ad9072237c041885a913f171c583487789763c3a39ac5c103424ae2179c27d0966171417946e1868e3c22179c30915960bca33dc25f2455102e31f840a8b6307ec2ea91e88b57012c02385b10b4e0952069c5f107063ea2027c0af246900263d08ac30012013c5cf8153029e2ec42098b7e815b2b0c1a28ac0809f002402787a1029e2fa2027c0090f422b0c0278145029a2e042098be0809f00243d086310c6603bc37087350c6218cc077804f001216ac0a98877093602b405788ad09f21c6c0b78bc6815b1b845b28ac30dc2054c2098b76809f0024056804f01a6227c0a98ac30cf62e442098c82915b05bc5e1467b958619ec2068b92913f1e8439acb671779034e56187a1028a2f7c2088b80809f1454004850f0a7e1e8402780510c6218cc37080ef028a08f406940ad8f4202b40e2cbdf0cf62e02056c0090c6218cc0a280ef0dc207140568b650cf62dd2370c0350a2a144c610467b88222b0a0e2cac300a70d1444f40098f422b0c1a28b6101662d140048bd100a6054444f405395860ec4612400996c202a43d0867b00122ea41918b9f16d62f3c163823d17ad002633d8b6101521e84004823906462daa004c67b16862eac5a28b1b074e1e84027805300a22b0c456832317be2f3c5988bdb066610841ae86e10e6a00240e248ad8cf61e841918b9e8cf72d0c5d58b4516360e9c5b080a90f42029c31285110c3a19ec5d489c513f622b45d78bb5174a2cf459d49fb8c4a187433d8b5317a522b65d486251756187433d8b1b074e22b48eb850f0a22287c51389fb142a271a5a9c51117be2f945988b3b8cc6289a456cbfb175218945d5861d0cf62c6c1d3851123ae289c4fd8c1108422ecc4568b70938b2ea459d89c517720b0460b49c597520c844e24b1b8c4a18c458d844896872d0c5b04b4596c202d463f91ab16892d1e2d1859b089a181a5a2c7a117d12d0e05a8c7e96370e248ec48ad808e00dc312863109e205441f1884d072a)) (q (ReplayFast.packedGroup 6 0x702217c78f05b907066b78dd7038237720d5cf37035a18e478782e317b20ad40a882d700520cbc0f48f5913163c5c785859b0b3246a434481ab0cd60e64201842f15f906ae17186391e1e06b479b8bd9056a0544197854b0652052c078819d1e2e06ac4c584bb1e1616d424f861512763a1c11e84cb111e147c578892114f1147e28f87810f123e7479387550c36295455f90c513fd223e265888f1956147c3c48755068e1062655cae3124229925ecc62905062b547ff4b6f9d22350c2088e9e8f0f43d43c38f089647086c534c51b09191216242906114d125566dc8dc70be2373a4a8ca7314ba24640328982929f0c4431c8f0b0b324a1c8d4894f08aa0c4c0808a84929f25544a8899d129d255631c8f371e1616641889287020229e41898a2292a318e4785859906224a1c78b8101141a0c4c531494f862218e478784bb1e1616649438101128728641898a6e9273195c9968674920b391473a8e23120a366a495c5a10b322f62027c37b03ae044416e871d246a013c89f804519a5248609a8db11aca05a4672406f80e601bc23b491793c609ec4c44905831a0702121c2431ad616ca42cc3a1094612223e7ce151cd20a6c6a0448d891a2552226c283036d06267cc8d84830f06240c387cf089a11c427c860e8f9f06240c38b6f089a0f748da470187be0f74419867d0c060cb234cc2e320c5123680d870112561a64818848d127224841ac890501f613044a1865108ae10a43ae87470af51f162618fa68d3f076c7ef448d87ee24841d1869f091a04bc09a8301122d1a7e482876b0d6e1a7c4a8864907ee03ec21583590e0313ec4a7469f8bd60fdc1d18653250e3e541888917120a04d413f8651258a123234ccf3f12a1199627187cf0d3114de0a38dda883f45dc3b642818c923df43b991010a6e107c33241ab85023c6488d814b23a9040638a81010356429c4bb42d7836e0b7c16b410182020c5425d869e82032c8c88d812f23aa3cdc42c8c43214e052c080819d0e022c0c4fd8b2c8e032c8c8ea911b0296266c1688101033a429c097849f1e6e310c32587010ee61f143b5874b1eda44445784b239e6e21640d58c43214e26bc4e88d491385216632f81ab248e3cdc8d48c43214e2164140911b02963c6242cc9af1372270c4ce89cc8bf7238481441ab9e6e06aa1f3c3e7202511e674d8d51053a388a1b0c85912b506ae1468c43214e06ac0d686391e1e3c2c2d083610bf6250444c81a1062a3e347828479037618a41448f1516460d1c1738e1b028e03fc6e8816b1ae52c8e65583268bf70d840d586391e1e06b48d490a7060204bc25d87350ad3256c4ce894c86c306ac31c8f0b0b3e3c3c62190a71a5e09ec57883f10d0a1e343b590cb164623041b082e70ad10d861f8868511820c5483583011f1a18a431a8289025e04ec0a38f151a7600ac195876b06862d548658361164506ae0d585d52582429c62185fb15e2361c59645fb835617ec8538c4316060e842ea81ff094e4aac575c76d0f1917ee0d585d51886429c960875b15d634e4325827b0a1217540ff85fb15fe1a141d084a307e24aac37445fb8b82192c1698553250245b41ea87c5033a1e142fd8f889a73283451783f111c212849844aeb83fe4dcc138911d029a3c8a0d5cc43214e34e40d58d7d15e206848538c4315e212ec57591110f121d041f98a989afb34e48538d7d165a12ec6c3cb0b08ba4baa6bec065035535a61a39027222106ae69c90a712be06ac25d894c8357429c0d5890e9a93238477941aba14e2554325827b09a6310c85389410d0a0fc447081aa9a730c5434f4d2fa14e288a478c07121410a4e478830b12f90a461498291052a350a149cd2f0526385a68fc5cd0bc61812467c0d7119d344e06a91e08f3702a48f143a98b761e141d4879a9a1b12e48484d07879618ba677c50f0c7618da674c8410f2e3bca671c5d324c1034e0ee80d2967b049c912456b84060c541284569862a195483586210cee0ca4193856b0ad22cf266bc6550ac218ec33b4cc187124952655c6391ffe19e445e83288a43142414e8293255214821ffc3a107fe12ac8d345858d0a1612650c18102fa11325edc02d00662f6a64dc65708d222ea644c6530cf1316606483e489fb110c27e4c318ca621ca612cf850d2d018e25d8062984303849504c1d8ce60cba608c2e31f992f6e1ea83b497af4604784481d862a0c0440e92410f292f0e0168033256d1aee35d829d0dde2d1e36988ac801f003c5a34bbb801e493a4dac00f13692136007884c889b003c22643c5801e0f12307c00f0c1d118e00784628673003c19c4207801e081a5d7c00f25212eb60078d7c974b003c9414b91801e326a142c00f05092e060078fd68607003c1814b7b801e46fa5bac00f236d0236007808c96df003c8d94b65801e46b25afc00f22492d5e0078f0096ab003c81e4b53801e38e25a2c00f1f792d0e0078e9484df003c13747e3801e1f8a390c00f0e412cf60078bba9197003c46547a3801e1e8a3ddc00f0f752cee0078fce962b003c7c347b1801e1ec2583c00f1ea92b2e0078f4a8057003c0154075801e01d2562c219042a32aa560ccb9042e3862513c00f072a3f2250ad00502ea05b46b848ab808a22aa35ec0450d7907060e881c083fb0c240fe462d806218b22c4c5c125e508462c48210904f) (ReplayFast.packedGroup 6 0x3402490c045124133366668d6302ce3602666c16b02c636fa64ec5ed07aa2632613ccad19391f0e2f685110af21f0a60dc02325792fc65618227169e306c6138b2317e12c5603982e881df03bc58a4cbd8a263dd265bc395229132c666f81691ac121be66a886f1b0102e605c83831fbd314e01980b918a532be2f5905c995b07740ea81db1956384264ecc9d1957072c7a7866a993b075c0ef8e0a98a70dec7ef435b86b61b2c0514c0b8a6a25ba0f1c04b03c601d25b7cb6f1b712f6678c862921ad2f5e67c8db902de35e25b7cddb02c635e250aca151a0a37ac0b48d848403168410081fb24c51eae05a80a91a2114b60ef87aa8283008401281408023004450a852c936302e44d84afd997e302c6884079875a025403c8d0895d70eb472c46cd8d9a1b2c1e580a295c707a40f782b09583473404e4a6594ca33b2005c379001529a66d98cf302de35c2532c86f1bcd295e68881691b3928f602380bd00e926c60558d108fbf0e3c3ef417f82fe060c03a499789b239722fac5b90be9254667c8ddb02d235e23efc0c90fbd253e16086f08baf371c4a78dfa8a47148c2eb4089840a0224127494f82c6367249cc1691ac524de0cc8f41057124be8368156924300fc6694217842e29a2482c01f013922e606a80fc911f36a40b48d1c8fbf47348fc47bb808a32723d5c38523cd0fa62f683e88c8f1b3c323478f887e04123b2c11d0e6b262c07f47298ba618ec78d4701824211f237cc42110f91bde0959224800b0afc00246ad8d161a34265422384464ad2335c66b0d5a07740e78e328d5b19ac71681d31c9d19ae0e881df03b638ba31cce35039e3942301c299053a383a2d8c5b30926022a2b4c3c50732412a29ec4e911e114b66af8dab02d23372008c01102e6059c0b88ccc802300440b28163199d0056296801502c63362296cdb1002a33c228fc1511e1d11e623c851f198a0eac65e451f875a0ebc76544799d8a32fc1d88ede86870d0c142436786ce32bc56041ab894206aa223c2e306510cb61fb90530b1506a638083dd07be1eec41982750659069e09480cd0ef101460fd850f0ba616ca003c8ad0da61b2437781a9034e0144003400b8dd61ccc00543f381920e3c1f14361819e180c8fb422184760e4c2948f59242a088219fc12b08ed00560b280148673068445c86f922210b5e28481a1266d0b561f7865121a906660cc81c8851709f413f89768507377c73d84db1ced06b6294917e835704d498f90f683370d4c29641598096079c03a404f9e2e013a047ce9326363a72027c19b1e6e013c79f8af0809f3cd40d5819b02b2013c047894f235206b40d0828b06020a0a145c1a122e21c9c3a59110850718e478585b51e1e127c79b895114ae0d1c88883d50f121d943a087550f560ecc1da8a3d0b1a291c32b8f151f823a4a0d5c1ad0506066e0cd804f0601066e79b81ab03363cfc53c419b8336253c0ac91710e521dbc31c8f0f093e45ca0d5c19b00ca05620cdc1ad1e6e123479f86391e1e46a425d856882b3023c0d681591e7e23e20acc08f0336013c180808f0c723cdc8d481ad02b226f40d5865319d105660478f370c72056414582d510ee26c216ac1f70bde2baa145c08f0c7221dc4bf4159811e3cdc0ac899d130105660fb808f0c723c3c24f8f3702b20fc43dc896c82b3023c79f85af1325013e31c887702b2023c8d48101009e0b544e6404f809e023c31c8f0b0b361664344828a85ab040416b8159009e023c31c8f0b0b36166479b81ad0d1204bc14589c3131234ec3b682d50bdd0b5e0ac808f03373cfc4d74159835a3cdc027844f033618e478784bb129e0ce404782d7261a04bc24f8159074212243b88fc322e23bcc0808a6482b305645714339891a3bcc49b42d7837a0b940f4892e8337134c027812f011e18e4785859b0b321a24080819b0517194c81f80eb09920504145842c833704044a78f3703360b5c18381f722e21c9c3a5827d24e61b8457842d794f21cd4531429187e60d1c5eb42839e7e25020e0c1f718a5013e79f8f35099a013a0d5cb290f4e1ef20cdc1ad1e6e123431c8f0b0b6a3c3c24f91a906c225041a38d3b07421f7a027c63910ee013a01accb7006a085410d8cb0806b00d4656404f8c723c3c0a38f370c7206ac0268f0b0b361a2402782e70d5a46a41f0808f035a0b940de8f0f0296253c2d08e010506070432b8939067e111c419853d0c6a05340cd8b57010a034418e8d471d123874759829d131907068d4863907c23c2c2cc903f011e07040c58478835718e47858599207e18e4785859b0d12013c17386ad1e6e023c0d682e5037a3c3c0a58e01088a46a41f0808f03560704141d14f1dc107061f0898d12d616c44cb41aba3520f8423c914f03172a7c1e58b16809f04bc047894f0c723cdc78791a9035a197c33c867d0c8a194c32b865522fe12ec0a5814722fa0ca41978237047a3fe41c68397062a3e642658905090a013c8a7898d16de0a4418392d1126d013e6788d271ba637b46ee86f7015e013a047c2e30c723c2c2d0859f0b323cdc78791a90976262c0c582b321020ac414190d720e23ffc0a580f702a2055423b832f1f6a07c47fc8afd06722b2c060808e83170b8c4c58f170c723c3c25d8f37035a197c7ac8bd9056a052c0a882d7031606ac7ff867d0ca6195c92e84cb2012))))) (q (q (q (ReplayFast.packedGroup 6 0x381e54b89e78106279a202c509080927f64fe8adc8e7b1cf49574def84de09822c5c11f22b90ef61ac850b07ee3ebc1de858b0eda027c0fa87931bde09526ffc39f0b763e2a6fbc4950e4937d631486788b170e8c7b9858a9be7154c2ab42c58b760b126f8c269035e461c0df854b06821a026f7c1bf035d17d62a885f49bdb20cc197435b807e0d6a6f4c61f0c4e19da24ec49d1cad379e017909b138937760e881db1c6133366ee8e76934335b40548cf2892311744d040ed81da1242249cccd09252dae5de817316d5378e4cd8c1b0509014602881fb2389377665f8e5d1aa63a746e88dc69baf076c8c84dd383da06f2300c0b303b61b1211acd6b0c0208d2362c2190d8a20da6e8c9c5221e20da0acc39302b103ce08980f29b6736cc67981731bd5373e75e816b1b4d360e13487609a07340c6c181691bd126de07b857516751bd613e86f48adb172c2b68680922b013c3ad48f38cfa19e431d917c86a323cc1a8830d122923ce4db897f061623ca1a8c94b060e29b21a7c351069e01cc8ff4dbf9dca36942108ed4951b2a3417b4db19092362a6d7c90f062624726d6d0c708a914b608c852c9b57032404e4da9810628a2068c09b01a1190e3218b409b3f16841274d99992a322c26b8be88e8b03e45a947118e221d126cbc4cf092d364e0ee86be8e231c446fe84d51bf536468d28a449adf0f245214cf199e205d46b74d8f95860d146008c1717062c4c8fd4d8b87922aaa5accac307620eac5ac4c558b46166c62a86049b13178c8b74d8787320e543044d7d824e4cba6b3c39524a935961cc83950c1931be561837f06e631ba6afc3471135213e247884e8ccb171425883c90cc91d9e25087669aa316bc2464a9b95362f926a0cb19115d34be0238d2e99c70afc69f4549847e08dc2a4484987aa2122399c73319c605c40b98cda99c7339c0ba8d668e6734146c2816f1b810d76399835c99571a6c48bc91719291d7e3af8e00990b352c69181711a41319e75d8da5184f05c46e54b679d7636940ba8d18922f213438d428b8516245a548c313246122e62dc93068ae7041c45c41b18ae606c2198c0a90661247e2e0891e8cf70e5433d40d38176034a24ac5db092921261e58a9e8d4734646ff81651b95127624e8eb48b7b1c6c64a45b78826148a2a2ccab184d148e7678b671cb114767708eef1cc90d062cc85a104990bee0f481bc836306c467142b78b6e16f424641bd889a06f2157d21708f100560a480148553052469c426185c60cba09ec18508950046008903081bf075c0e88e048117043c08a8d3e802b00546e640118022319c0a4801118ce049c04585ed1aa211ec1c8814b08f1022e0088c670292319c00880df024e03e4156865302961a2c6be86a30116212464282610a8a0d0c09e42618116319c00888490296132427684788117004463380df024e03e41718c6700221a2c3298d7d055e13b4260808b0d46037c09380f9055a35940a585ed0cee098415986351abe148c23c4261855a037c15481ed0c6e0adc1a084910a4a0bea045cc670bda022c1178ce523ba1e92045c0111afa319c06f812701f217b4171868b0ca60abc23884c10d46037c09380f9055a19dc7f8808b0922306c2e986372436350411382610a923fe2157c0df1522147424882ae9afb319c00880df024e03e40a184469acb052c7884ad395a637926afc63705f2022a6a0c2a903da44ea633cc6700fe0c646a084ef1ac9350679f844a911f223c7014c6798ce35042f68f3f1aa200446af8147072211e26b9cd7902d6395a633c4e709de0582629cac31fbe314c1b98c669adb02ac0588ca28923124494d4d658022482c50a4d4180221324247816094af295c6fd4ced8dee11e2670c31f0ced33566ef8d7105823762657c9cf195d2d9e2f88ec49523112c09392a108ee0ab41cc867694d32d9c5484939821204546bd49219b5235e42f88d9c893b17c475f42fd858e0b0473640b99b0a35dc15e8d7a802317b479f8d510896134c27784e702b60574093921900fe3bec23d892107320e446a0801112720bf418e8237006636dc24e8abd14d2074c05c493999da33540b2893899ab33840b18cd48173045405c4d63829e11e26b0cd111b8e05bc6ce47f3818e1fca6a3ccad12aa058c2eb8b6f0be236a2664ccb3199217c465f447d80be016c23e4d439a8e34d26a0ccad1a8635042f88ff49abf13bc8a24d51872a13b4478847c9a8f35742f88d5299a305946824cb19dbe398c2f88eec85fb0bf4658816502c633426a1ccad12aa05946884d419fee255269cca691a72339c0b48d669a7305940b18cda9a5f03043f94891912237fa676cd6d19da05bc6d748919122372a656cf491bb5124e6f38d6d02e236ba04ec081013904f642684930279100e24784bc856f038415481b70c6e00a420141999e82066415b444d856a113415840ef8c6618c40774285850a0ad21a1c05f00b611da09ec13d09220d0c31b492180822482613cc27195a381c0ec8e4e9a4f04b41744d0180e64532674c1151ebd098613081e2845f166c2d6822e99cb166c2d6822c99bf167c8574c518b324d821b6c38b06d91bd60fb8c50810f029401080870de9337641283cf10352c864ae830912351a562dc919d0d291cf639e92ad164109ae135832499b342248214cd383ca0662667c16b02d2) (q (ReplayFast.packedGroup 6 0x4e6326859b0c3a003c785809703de04b41a18395019e13cc70a8ac102710d0e3268097226a166c30e800f1e1619cc592831d16c609542de884f02720d0c1b4484f8f42003c3398ac3068a317c01985110a26134c23487b718c6314c5a1810921522dfa12ac5a30b5a44c412a464d84be025a2becc4b17320a74600450797d22d0c5cc44d98c66143c1598bf11eca075456285f1153504e625e8369109e055a04bc00f0c4a168c2cd861d012e2d44303867723ba04e426c8395229208aa26cc507027216b42cd80970c4a18745a8867723ba08a478586330afa3edc7c8864d192a13648af8ad7179919365618acb188a0eac61e457da3ba05241154507812e189430e8b510cee47740aa822a8273025c312861d16a219dc0078ac30066144428984d308d21edc6378c63164a473c5f487a11fbe042490c8bb8812f04e40078b510b36168c3038097072a31640b0413996a2003c312861d0cee025c1ca859b0b46181c2d684f3229204e210ac21504322d2a1b4c5150a2612f45bd8156812f025c5618c950756104c5c7409796a2189430e86770b3616b404b8139845a0714115409796ba003c312861d16a219dc09688470b46166c3058f0b0c6218cc28885150a26141c2368b1b097a2dec09c932506d210dc59a80ef1632025c5834507801e2d745a886250c3a19dc1a189b50a0e0b8c8ed4507908e168c2cd860b0c3a3c2c2d686330a0e143c2888229057215f45508acf163e2c9c53989bd091a0fbc2ef864d0d0609f496e4b5d801e139c64c4b51983a003a26cc4d918fd2d3e8ee822a96872b0c01987a1021e3f7a58dcac30a1e0d1c4594b0d821e04545c3485f874e191e5618be918fe30045cc8bcb186e075c32391ec845716b42cd822b15860d14287885e8afb2b0c5c68c00874f2dc411c8c0c801f2a040078125179e15f41d3815c900b2f345868ad7091915f6007857d02aa0494312861d0cea2c6c402877901ba030c5344b1b80922e8a56ac04f15970b8c1a848058ef2030c5a1457d801e2d3c561850f0b3615f440291c70d5605246af884d0e362d72402c00f029615f22dec22f1586143c711457d95860e9c62083a7001e4774117859b0c3a3c2c2d686331f22472c63a8b4f158600cc3d082e3164a0d446048bdf17ea010c0e68fde874f003c5a7859b02aa3edc10bc6ab0b79003e0078d99169e15f2007c00f17d10756561850f16a22fd410b8c4680a7017c02c83e2801f143c312861d0cea1444029880520ce17b45d587a1001e05347178ac3006616b42cd8515045a2b5461482e7164a305c0ea8f8f00862c6c1d38ba11f51003e0298b4f02ae003c5d58cea801f03242d682e323b60b94173859b04522b0402f800f07c12b263d08bd101662d22029cb4f00a6471c2becac30a1e357c426859b0d561c6c5c94053969e014c027857d08062f8a2bec2e3009e2b0c287814d176e2fcc6af8bbb06a1014e5a785ad0c66014c02782e31f22472c5c4825f06a1071656183450b3614540f5926280a72f045648c750c4a187433a91cb03e647042be90d7164a2b2c8ed8c6300a607125e0c7a117ba02ec5e84b4f95022f045a78125179f0b8c9634b4f979e05845a786250c3a19d45d5859b178216b46d5822905c6474a5e7cb4f0c4a143c288861d09d219d440281f320ce0f7c61d92490b4a2ecc41988799586143c1a388789783189430e8679169e02b409286250a1e144430e8675100a07cc83383df172216945d1c04714d12e866348ac2969f189430e8679015a2d3c0a58504969f30d405684d305c6477463a85110a2a3d94004810d237a2fbc7198bcf169e0c745d0816b02c62f025d0cba1039a2e8a719cac300663f7c620cbdd075a2d2261ac0ad02aa14125e7cbcd039a2f3a60fcc01039a305a5a7cac300663f7c0ea8b4f075a307a5efcbd5022e31025dbcac3187a0eb45a84b89958631042088b88838b38bc56180331fbe0712029cac303aa014a086cc3502192e7e5cf8bb717bd2dc6022803f16e131d6561837b06fa31d2717d1eb23e131de5618b5d98ee0eb45ae4e2d958631fc1d68b609c472f345ea8b4916462f925cfc119022e2f4a086cbdf021a2e7a5f7c04300822e8a0eac1d5039e2fba43ec53510f9226e071889b0a9e227242fcb1310be1232380c5a30b361c02704c5a30b363824303457f80be01742bf4e0995ee182a4a2d157128937762f18e1e9a6f02e415f8d369b67042c08a8d709b63178c7044701886e1c0231ccddd0c71361e6d9816d02ce339a380cd870e0131966328db100750bf671f82fd1b0938867528ea109aa3a7258ac0711629387e30691550c1531a61b9837d18d138766808d269c37229453147bb83a61eea70bc1d703be38aa6a6c02f006635326d8ce6d1a6f0b1c71a456f8ade2e0c0e14d2b9ada26846544c65821634aa2d0c5a118c9320e0ed8fa896bf11140268b5e97272e4c2088c829a570afc01d48f792fa26aa476c8ed11ee020c4754d25822204546924c9d88de11b403a46038c0634ac14b8d36931f2b2c224418b9b62062a4c6c98d09a632744c74e15825a11da10fc1a10b86087a42bc64d10ad25be392808312dd25f64be808312d138460418a0486930d243924e0f873237a2705cb3b064d0ffe09783fe9c13172c30543bd8d0a177c1de4abb8bd24bc24f9c9f301062aea452c8a51605) (ReplayFast.packedGroup 6 0x1a9c0b38099012e04344fa8156821b168c5d5850f0a2a14fc0a681c5136644c4086416780ae003c2d186330b36059c0a8832317f60ad45c184230c0a070c64f416780ae059c0ddc25f102d059e04b805703aa059c0aa81bb0b79059e0dd8bfb119a059a10acc4717ca30cc5ff8b9717921e8458681d71bcd075602b80970376193418e85a30b3618140e289a9102d071664f800f15860d14319850f0a222c4c15c857d137d06ee0078afb23961d6a0b3c00f0b46166c1f640ad97e60d0a04cc0cf072a2e0202bc09902a2026404b800f15860d142d6859b0a2a05541168057139601cc1cc92630455015e1978097013205540a5816700ae30ec5d08ac90b5a166c1168ac30066143c8ee8c63015a2fc463081d5042a06ec2f6825d1ec21bfc08b88f5178a20dc5ad41bb812e0f8202bc0570b3616b4116850f23ba2fc45db82150b36168c30491cb108e251a077caf714d502b62d6859b04522b0c1a2850f100902660568097001e18942d186310c6618ac2cd861d0132051c0a980ef0e022d146b3860a81df16b42cd8153045a003c28785110af208ac319850f0a2a09340dd4099865e09540568097001e0e340e28ce5013205343f480ee871b166c2d682290686166c2d1860706560e3465b8846871b0c6400782f70c660ae42878511166a15f42c98c9e84ab02b4007850f0a220e64907832e83d7007c534920301fd04365618345021a2e2a0b3c00f0a22143c2bc8e090b46166c535860a821b2dac0b3816d16d1025e08681eb04aa2eac27984f709a605541c68b9f065208dc04b8be918762e841d3839a871b2eac1c64255821a13dc00781eb04aa13dc007850f0a2215e40aa8b4f065d07ae0f5810c84ab382419741eb89e602b2086ce2d02aa04342cd85a3001e18cc287851503d614fc57d82b90c0a15bc08681eb09ea0c744d48b2504a907ae086859b0b46139c27a84d3001e2b0c1a2850f0a2214548a9857918be0cbc0a681eb226246f46498b6d0a0d07ae197800f0a22143c2bc8ac3068a317c04c80ef1eae10e46498c63172a2d0c5f4410d830a2b0c0f580ad081a04341c68c41021a1e8426c438da3ba16f2086c00f15ce0e341d385110a1e168c2bc9299102e2e1463a84d3080200240868ac3068a38cc57281cd169a0eb460744d9973e31d426984011752025c5f78e32881b02b44da814b03d612ec269800f0a1e10342d284d916922f545de87c317a218045e944d9973e16b42cd822d178231d40bd86e511ea2edc26c85590cd638cc0218b4d180a20dc5df44d9973e166c2d186090b5a08b45e08c75001e2b0c1a2850f0a22145430e8f650376151454d85131c661cf40e184d906121f922d2c40d0a1e47745f88c610b36168c3048bc109a6211c200851398ea143c0868e33119222c2211c00f0a1e14441348578881b003c2d1850f0b361444305857887db18142b741eb82aa05340f5424d838a0ad20f5c50f0a2a07ac29f825f22620934194823716da191a126c4d32262143c28a853f1c5e31d45928b6d158600cc5f48c1f04990e6e5618033049b1e847ef41eb8a06003c2d185ad0a1e166c288860b00ae15e40f59131164a093a0f5cac3068a16b42cd8099013608a407781eb0b4a0e6c21f919e80af003c2d1850f0b3614443058579108e475c17b400f80ae0fb402c824d001e13e421143ed87da166c3558513081a2d641f68c76881b0fb402b80470092003c0a28fb70e361032289c3ed1586093400784ef191e0eac63c43ed80ae18942d185ad0c3a0fb428986771756300a33dc30b113d144e007815307da09343b483230b36015c02e85ad0a1e145411681b706850fb62cd861d1e1609342d68633001e051c7c8851300ae0fb40a9815115860d143d282b517f62fcc5c1880b0fc20c2c563440d978e2ec40b78b76842f0eac63f4139976621e202bc40d001e04e4312861d0f6604ac33d8217001e1ecc095813909ee0334312859b0c3a3c2c33b80570ef51ece5408217801e04e40668217072a20ca10bc00f025204e4066877919d504e609c87b3109a166c10b47b3801e0934312861d0a2622f433b87a58646003a289c00f02a6144c2d1859b0c16054428a81530b5a08b42878633056a06ec5c1814709ea263466645138b5a166c1168673038a0d0a126c6250c3a093433c440d8b361aac09c891685671034645424d801e0c8c00785a30b5a0c7c592824c827306140074097812e077c0e98c06812f30cc0e88c14801f025c2878515027218cc00782b30a7e16b43d287b3102d003e289800f00324a8404b91350272144c5c187fb0f6e1ffc04b86250c3a04e433b8bab079231fa3dbc513001e1fec2888807009a11a47df87fc8a27025c312861d027219dc00783990f4a2a843db851319551ede31982b50566049c5154513812e44d455086250c3a04e433b8bab0b363c2c00785110a2a144c562846f024e12f43db8b7b10bd2b1604b86250c3a04e433b800f07322cec3d24aa1812e189430e81390cee003c1cc87a508e62cea427cac3068a143c2888b131a8104e6171861d0b363c2c09c884f15421a7448b4aa1801e19cc09c91dd0c3a04b404b862508d211c469792190b7a0524534484f8272003c339864da3ba05542dec22f068504e6171813886d3169418e8a14827304e404b864d17590d0e561850f1896327c5b08b231801))) (q (q (ReplayFast.packedGroup 6 0x55a18bc35906590b2e10b847308e213cc59d8c1d0c1d0a1e1f88d9084a7282c580808314c1085e0c8811f063209a4195411f84a6047c25d82170e2a190a10bc253042e0642129c4bb023e06444e982531b06190a129c4bb023e28d425b8191093e2c141f8884b04a63f1c55842538eda1dac3a583cd167217842b28655136622ec4b086e1165d085e1b2821716e9047e1c384b70322047c6c18e1a823f064425b849f04a6047c0e280ef1f05071650689410fee298a08fc191023e03bc281411f8322094c25b84bb09d209a4306854b1f06047c1888447159a019a08fc84b10820d82004c4c70cae0fec0e2811f0cfa10c419e800884a7360c0c8421785c62f6413089b716c903be07783df07ba085c6f641bb94ba0bdc0418a068337152c96c419183360a1c0c884bb096e282c8528a6101063cfc5804191850e066c0c88455096e3cfc17b8083037629720c8c2870336094c25b849f1e7e3cec18c90a50cb226a411582a107960b2c18b8a09103e208c0c88a04862f020c3fb893c859737dc52f42a19c0e28e2143c19b070e12ec14384550542094c56c42a18f1a1dac35b8aa905aa2ccc83a82cf14f62a0a143c25309763cfc1d090a513fa1e343b587710d6e3f0c79d83190cb226a41438c3f13de341c5144287950e28c4548895c84a7130c32d90750a06110c0e2c3fd0712094c7cd83fa83770c5c1678f78833712ec25b819b160a12dc0cd81bb14c62bfc45284b7038a140c1b289af06123a9a0ddc19b096e41e43e987730d6e1f543c287470b8a2bfc1ae8b03141a06ec1439115157d06ee27488971126134c32581bb153237ec76e85dd25b20284429846125f1071625b8a0d093e13a42e2827f06261fdc4a081c515f22bcc4d7830903fa3e5c2ca87d50fa643b439f870705a206ec150873b1d3107163fb8941062609fc2ed82cb127606ec54c89af073e0c241798a251bc21d0c0e242cb86262afc272830921de26ba0e1c64b0595066e0e184b70976212c24f8387167e2a2c3218a35262e1dc47e18a9112c21db43a3873f0ed60fc487682e313a60f3459c819b15610d961718bd904c219f407b808c86c31e343b586b700ce0fc41b2828b16120f5c865837f026a0e6c1b0437f86fe0e6c17989c3071a27221cdca790e4a0e3631d85d30ac21f021bfc78d0ed61adc1f8836105e629ec4d1436194f21c941b08a5486cb0b8c5ec90d704c219f407b864516aa15c453c84091445066e1e58589104e066c59741c386ba12ec25b81c306fd0a1e180906b062a18a431a906f0651070e425878d0ed60fc4180906b062a0e1c09b813b0c5218d41438329146a2d0482f802b0892070c1b2437f8f1a1dac35b838715c228d461f8b4086bb0d7432b830120d61d8409b86210c6a04e4132826720be19d4173898e86bb12dc83587610c4218a409c867505ce0d721b0c65113d90d7604684d110550b5e13d82d6842f0d8410b4009801217f21a1c0090b1508d60048234866300242d8408980120222121c00904850886004822085670024610428180123e82124c009049103ae00480ea84bb00248ad40e18012038212cc0090859095600485b2849b002431b422f85be0b845c8422b93e6291a10bc31d0cf904160828103003e01a40524215804600a41d287b083d728b417b41d59f3228520e2c165078506464d287d30ee61f543c285b90d06176c2a887570a72125495892e3050211640e881908387142c882871513a506ee1e58a988353027c87c416783ba09620aacf8125b104e63108df4821b0c446c340ef830e06a2056cb1111b5026604889a0807b01c401e40978232349201fc03f0661015e26985fa807b01cc2b4400f83ae233a004c00f007a017c02d800908fe055201ec0570d3603bc02b884d00121c6a019c0b30d8900260c28057001e2b0c1a2850f0a22145404c809700ba012c026857f00122f845988be5113a22bc4ac81b723de12c44634009812e00cc004800f0a22026428784ad1135002604b8099001e02b4004841d08f900ce00780970afe01240238bb502d22de2004c00f0afe013463780490012012c01e8057158600cc5d88c1318d6324408481d3066614d41ae86b08133025c04c813909da059c56183b116c2026404b800f0afe166c2d18059009a017c1f2810d0c0d059e02b8c8e815b30b4007857f009a012c02480570a2232446098c6b185e21f204cc0971586012402380ef07562dcc5ee4097812e059c0aa80ef0376166c2d1860701320e5459d812717f62ea405641bb872a2b0c1d88c5916c1025e04b816781de085c561415595860acc077cc9500af003c02b80ef09be015c09ccc2d001e15fc026804b009214446458bb916321be4638410d8096143c28a853f109d03be02b804d0092003c312863101de11d42cb813881df003c02b857f009a012402f850f09ce13a462a8c2d01de21e44e38c5d119222da077cc2d001e15fc02680490a1e144443f88b311862e9c4e340ad958600cc5f48c9f182e363c3d08b0d06fe1bb45fe405780ae326204bc00f0a1e1444077857880af015c0b3809702a2054c1918bfb045e2eac1a1409780ae059c04b8155175606ec2de4097821a015c5fd88cd02ce2eac04b80ad17562fec5c188cd187631bc1d3800f0b46053410a807f038626cc0f592b4821b015c0b38bab0c9a189402b85a3063a) (ReplayFast.packedGroup 6 0x332c45686d30d921b3c017810902ee026467d804d1a16012c67b805b00b2007402e805f0a561eec68e81a519ea0a9413986b9227a342408790e70282344456083ad1945043e0258cf7039e009c04c8cfb009a342c00d805d036e14fc1058ca300f2043c2c186731a2d09ce0268d0b003a0dcc89e8d08834b0a340248cdb02b2332c45686d30dde00bc084804d1a16012c67b805b00ba14ac0e6818d17ee069445586bf1946145c6888373240a34220acc28d0092336c084809919f60134685804b19ee007402f82ab19ea05641208ca3043618b41b9834b1a1109060248177055105660bb8d6d029210b204cc04b0092336c2048273053602640ac8cca8133012466d8099029e05241428cf28133328c0168273009a342c00e82db01320d341bc83731a3a342489e917919ea145c120434d8536012c024840919ee074466d810b0a561bc216dc29b04e6012c024840919b6042c0a18ce701b603f436f871f1ea60b6a14dc34d0536332a1a6c28d0d390b6e0b8802706423412142c16319cd09ce0248cdb009a342c02d805f083a108468b8d1b04e60a1214dc29919fd0a160248cdb009a342c2108d17083a012c2048cf703a2042c02d805f050a1c7423d865f05b50a160268d0b1a220dd4025804908121f7466d8d1b0842345c67b81d1021614ac45586bf19e613bc41283d1103509ce27684768483012c67b81cd0092336c08584090482332c34e828d23f61bb438c82d884830a6c0acc4250ae5043e0e5810f039e33ec0138397019e0da2087c37719e6043c04c802d0a56074435c86ed082234248998cf5053647ec28b917c828310442098d171a3204b433984f324e1029e14e88ac800f086c14e8006810b0ad4314904b0331009e05380851bb6009c6bc81411b722f5c0b880bf1cae399464b815902a2074e18c92450999056669a80851bb6009c0a08d791b7205c472b831f1ca2036c72a829903a605648ac41d3810a376c013814117ae35e46dc81711cae0c7c72882c1087105660428ddb004e05045eb8d791b7205c472b831f069905060428ddb028a32cc0a08e6302b20ebc72e4159810a376c05381591006397a0acc0851bb6050c69a8141081e398a0a0c0850a6d037e0109222804f10040138e5d01be0e541c7866681bf009c72e80cd023a012403a80df241a10dc73240df81be100433340df823a3e6c1a540278282100469a81770f06394472a80e71b72271436d8e65086e397c36b872f087e396c1bb841d014e044423284d51cc60114024811d01fe009c00f82850da61b240c08153196602d403d80951bce0eb410580df1cb105060738db9023a03fc00f8e57030205cc0528cf881cf04747c74051844e314466f8050814f06146ed808582ee039c5b7895124be39740428e6308620ebc659408581ce35e40bb8b6f12a239940a58d351ae6395424783f90846497c72e8273010a029c020815908b2399c30681d31fbe1afc26986d3115a0a3414e8e0d08ba05041208c6c88bb0f54167445981ce35e40bb8b6f12a239940a58d3501aa39541fc925f1cba111c72f8667102a0a3414e8e0d227a00a492b4447825a139c339927083a7074c21cc2451c6110c6073817700fe25421fcc17701ce2dbc21183f91ca205dc0738b6f12a2108c6bc8e6524be39741398085014e011c020815900fe265c6598e630296123c69a8de31caa344c369913f0d7e383431c81df032a399c92b8aea884700bc0168d35029232ca1fcc0e71af239940bb895116de0214053815924be397413980411ae63f7c1a6c2450c7109ce1c0837506f6397c72d8e59035b10cc82440e79cca039c0bb905f065d040e22e8ce881d313a41c7925481cf03946dc816519f205dc06e8d3501d2039c00f8027035a397c0248c2b014a01b403480c31cba136c0818441081e398c3338217069a33bc3ad41ad90723992053c0a701490566084810f1af2100469a40df84e606b40ac80de84e707440ef8e172146393203cc7ab15fa1eac03c417f89ce085a094c4b31f2d047e1ef827281df1e343b587510f7a0a7452d400988d2195c07787910c3e308c33e80090c1a0f741ef88328013002423480ef0cfa07bc32b87910c3e308c17382171722108a004c46901de19f4191846901de19f4094860d0b520f741ef84f1160e3fa400440ef8aea0fe42bb817f07f2461423480ef023e1412077c3f908d203ba1fcc469230a326c2a583f911322104460442d809234e2211c67d06461412206cf41032a3d9c978440999ee0b0466d41c381f6070a12ec25d1ee10ff60b28dbc87f7115c80743ed842e13fa1d3c4c920e90e966508ce085270e94149830d0612244a1d2ca61127e0c1c4d6439b80921fe2112c22503da053c113438d802218521bfc63b209d0d9679b910909190d862008d38835707dc13e830703550a1e236846f1c1507161918a1480cf085c06884f31f5a16d47c18d83096e127c0e28067050e0d761858ab4867b4064528424f8b42093a196c1e51cf10b2e3069227065d0346165819101a211cc23881b996aa1d82068c2cb0322139c82084b705960644239847108d213cc227849f01a207140dc833d06260cb219eca55201a40cc856432d84fe29ec33d89348373278c4ff85f3121d03465aa90ed03f620cc0688b551bde43b4336867105ca28f4113822d0b3a174c15981b90282)) (q (ReplayFast.packedGroup 6 0x29dc54185cb084d09de81087d70d6a1f4c3b984b10c92115c33482d109a6138426e817706761212135c5ef0ea6296a0c5d12d04d628040c585d50f921884884426b9402062c79b8277211a3c0c89d8541028e09aa13bc31503170e6c13b818b0c7e34340278e1a832b18444e1418b873609dc0ca85ed0baa0fb41fc84d3009e2c0c59684b90a76062c1f0834f11010fe62ea824287db1754121839b032a0fb43088a7887db06541cd80830c22288a13bc3f9093e0fb41cd81950baa013c1218277155d0fe61f6839b032a1754355882d165a267412143ed8baa4b040ca865f0eb60f9e1ea83e684ef0f541d085dd262209dc3b643e587aa1e344ce8f9d0a6629d213bc7850e7e16ec1dc85f70122095c87d41958baa0654121c04f25821d6a114c9b3072e4a620cac2770baa1a241389109115217940fd86811f5a08a4472824303290f46269880e876f2aac470930a84ef013c17b8277076e429c50983a514b90ede027827715fe310c5464277809e0bdc0808277074b020c22a427789a623847798a730c7e4422070c0e101f10076171801d065109d60c3860d0a0a09dc13a80588737222488441a78b42069c2d442f1849e387a0bfc27f05e1001e003817e86e7001c1f64369800e0e92033c00700cd0a1e00382868373001c0dc422f800e08ba10bc007042d0646003819081a3001c06841a7800e069a1a6c00719390c0e003848085db001c3f94187800e061a155c00719410aa60038a268537001c45e4285800e1de2140c00708c5081e003820684df001c5d74255800e2e92127c007172108c600392088447001c11841b7800e0c0a046c0070119066e0038ef880eb001c5ab405f800e2d5202ec00704dd016e00387e280b3001c390404d800e232a025c0070f4500ae003802a8093001c03a4047800e20ca00bc5bb0335001e00b8006803312dc1114017850a0162003c017009200640038017008e13b427488e9009212cc02d804b1115011e0238049802e001c27c84f10736222c026804900ba10f476b4047808e01243af405d802e001c27884f91dcd016e0238049097e2264255889480b3001c02c805f07c9014e2e081b6809701340248dbe802f014c003c24f00962364025805b10b6011c003804d0092005c0a387331ac20c7c66e805d05560da416082a480bb0f544314017808e01243af8a151a720c5400b405b8096061415488708033016c02c801909763ee450087448097093c02e804b04aa206c07d901b10c1095602483191b090176127804b009a011c00383190699012e188804b0b5624ac140404b8622161c026805d00be24ac41d86190cb6194c2c08f0b00962344463886d11060dcc46e404b80ba161c02f83111076194c2c085ab0bd61a2c495825503f6196c02680470096092c12b829b05da2144392885510860dce2a88ffa85db0c44023804b049616ac2f5868b125609540fd883b0ca6196c12b858705da0c4c41a42ed876e0bb42ef837285db142c34182ed06161fbc30b87ea876f20a415582c706d10dce2fa831310610a6e433886510d620fc3f385db061617d2127c24f05350da60238007009a01243d68d94869b3ad41df8eae85b712cc6d242ab808e001c026804b1c860efc723424f863221c4023804b05520c842f2824e8553011c02687db000e012452b8169077e365207ec6d90dd6451c07e42a59cee0efc739429b8096011c9b340178032005c7f342858bc6161c023805d04d20c6482e42738b8a204c8b042638bba4a4a12ec15d1f620582120c7d924750856026821506dd088e2608499092e169c31386a4839b17741cf83cb078506562e782632162065411441c191d60c2c4ba41b787e20e846e14189836e06244d582ef13a106de0e089d105ee038c0db8985063225cc1898991079e4a7a0e0c189135627441db8426831327440db898520360c644b9899f026a0c4c07d81891b8106de85289d0834b045405b869e82b32994667886e828304d47e2872b0381043e6f58cd11b81042612e843b2151029e26280108133152c22787b480f3171479e401d85c6266c0a190c8800f33fc0538cf3000e051404c8cfb0092006e18f8732800f029c6798ca3000e054468c801d07623422003cccb003a328c0538cf3013233ec003828d00f208641918026800f012466d804b19ee006c67a8007090501e6684804919b6328c45686d30d9201e48d588088037086c35d40079a12012466d80a719e6026467d801b00ba017c28b800719ea06d420984111a32345c91486730e51029e00d805d02ee043c0538cf5036a120c0848ca30d3a332c0b0801d1a12026467d805b00be0eb42088d111a2e0504279872908fd04260248cdb021206dc6654109809205dc00e8d091a72104c0a68d18803b007402f834a814f012466d8109009a342c0258cf700b6017401881cd02b234240d2822319961aec053820b0da61f7c4558d108447012466d81b782920a120d2c04b19ee043c0248cdb1946086c35d869d199505660258cf7039a00c40248cdb02120134685852b06e605646518d6d04361ae435d83b111ea332c68c91e50296339a0acc1590482332a0acc04b19ee012466d805b00b2017402f81b6821f012c67b804919b6016c02c805d00be0564665810f1ada02dc01381a519ea06de35d820b1581069600b8222821f0a340248cdb02b2) (ReplayFast.packedGroup 6 0x3a7208cc1631b79045e19e8de4819f073c71d40559d1a0c9c74b81ef05362b8c0f1804d0a8e39ac7548e3b1fda0af460540079d4e20e40034045875a1bdc7494007800e313c0228055197202a405a80b319fe3a7472a84f103b101560038153029e3514750840f1d4901167508007008a32e40a7800702a63a942078d44808b011474b843f243241249984045822e36f401680cf1cd63a8408c8007008a0ddc0d286bd0d7e015436386d30e06478c10584011a8a4cc420791ed25ce3a9470c828d09d644cc1a790a311c23aa428b8e3b0a6a156a0d2c0cf1cd6001c08e81db03be02dc72a8ea901d2023474e40cf800e0c7c74680cf19fe045c0b98dbc822f039c00340e9875a3a4a067c007243a007c82f4007800e3e6400392191bca36f40b2934d19fd02de73581d7019d001e6f2833d086e10fc2208ea11d2e01141bb84011a8a00bc1e98e6b000e32e405b81a5081e39547528e6b1a8a00bc0228ea11bca4cc4479875b032213a42f681571d3a3c8467f83bf07b61f44067c2211c3102de7508377008a379408b84d31dfe033c6f28ea109ae3a9477f80b701d24cc2067ce6b1a8a00bc8a580cf1d524d0c0ef80550e064cc498d88a30a2e17b42ae400787a6100421b8ea11bca110400384d700fe3a9467f814d07f9001e6a28ea1081e3a9499888f3000e1d6a1e9c3d320da36f21e9c7a9080224ba19ec0b101561dfc65c40b799fe3794735802702ca2b4c7538dbd01ca4804750802d0a56076c6f28115016e3e3c3c7807100d23a5c1bb833d1f52134c1f48efe8637064427f428f9cd60a3c6bf8041005e379408a8c4d189205ac5698e8d047a497c0138e9d016e076c1f6857301a64c0c4a983d306350fb616083c1848a38ea110ce6b189e07440ed81df1c7639541108ea88777495467f43a79d4a04b40ce84ef009611fc0a28f11044e0d9c25984ad12950e6e6a2819d1cd63fb489f8b4687170e2c2778433067d0e160a38dbc86d70efc9208cfe867b01141bb81a4809b07a402642d7872a13e419f42958caa197423d42878a1a11da0f8c0c90091066e0f8819a84f30e5489c41ff820e00bc02083770ec5076611a83e0833f195c15682e3050e19e20aac5bb02aa41e20c7cca7194605a4654411380b2064402d40d9965a20b45a0407d8d0a0daa03cc079031e0fc41d084a7031601f40ff81131f8e0d1c3b680d90e7e4aac46285cf167d044e0c784a707e20d1c420807900fa044c20a841903fe062c2e083a10d0a07642a986610a42067c3a592ab2222173c14a88df167d076603c818b15622abc03c807d031e0fc425380d91a7604bc83286290c420d1c42081130f2e10520cfc5090faa1ba47cb827b1469044e0ff818b094e0d1c2e083a107e2152c28486850ea61d343a8874b0e7e4aac7ce87d3222244342cc85cf1a760674048812f044e419478182790c521b0411b8543022615343278a2e822741e459c407d831e0fc42538079031601f4545878d01b30d1c3b6876b0ede1d2c3a887d72222106414e8f9680fb07643e6874d0e72210419e851b031e067c28c803104fa01e410583a105ae0fc4253910d14b6044c20a83b3016a0a741c280d90d7223d48f1809500fa49ca06cc18b11cd035e06c80d709150cf60ec878122210b5e25583091f2d07667ce931680f3063c0328079094e0d1c2e083a11082063c3f887f505ae0f5c0ec896085af01e413bc91d04ee013c4af42778106243a03cc18f020201e40328961212e253203cc101031e061413b896101de129c2e0869700f21f543e9812f0e7e1d4448f4277830a063c108c1a1094e1b844fd8789025e1d043aa891e83b31a5c03c87d50fa61d2c39f875122220eec9298113033e01ec1c180b51fc5068e0ad8f651121044e1f884a7068e296c0898414831f170425383470742203440885090f1a210477987bd0eda1dac3b7854b03b20e1439f87510fae0ecc8868a5b078e02d408986b90dda063c2c285ef0bb227340d18a7f13a5068e2e68604831f063c10881a281d713ac0034037a69e03ac0ad40199e7e09dc19e803700320b5c18c9031139e13043928a6d148635bc22b839f07350d2618c928884ef09dc16dc31924fd09de16b841d097212ec10ac4c9206100de5208215006e0e9c0718019150e0b5c3a784b9105a3bdc53a4215806e038c4ef82d70eb242ca01bc2d713be194400c8a8724fa297c07d83ed07ee0e7c3a483590bbe152c215875d0e8e0f0441383c71a3e0bda00cc01905ae1a4419e8a41006e038c2588319139e1c942bd8aed0e8500de4ef841d0bd61a94260865901f61bcc6d38ed71f32085200cc691006e0cf416b841d04ee102c25b80191f320b6a13bc2d704ee28ea01bc33d05ae0fec01b433d85ae101c19e8a611472108c4ec80fb08a60d22211c4b314c10d262e28649203e40e43e9854b0d6e10a41a983590691101e16b833d080e406416b440b81f6275219ec2d714be0cf454343a79482297c16b841d01c620f41d38724867b107419e44079ca6278216bd01b05ad0fe652f8a410b5e29d216bc2d707f2294c5288a491e6e292c3088a4f26e612e42058a4685af0fe494a8a5314a24a544eb864b24fa291c1f886851f72101c0c5897b14960b5c48843f987f24a5483c87cd1f3a40c4260878d148d0fe680d8a4907a2403c51b43ed89f61c921cdca710c5e)))) (q (q (q (ReplayFast.packedGroup 6 0x5140a380b5094a023a022c691008a0c3418488fa816f240c186896a816b25a41868900811b097c0078007007e06141918321011a3e34889879d156e49ac0a18145028e285c50584a3011d023612f800f000e00fc0c2832100ae105c54990b680af24344f0830712e901361af8448801f0c8c02b800f009605448ea400f80ae3cdc0469001001e001c01f818506460c8448a84ad009a05440a18c66809b25dc0268147190a0a6414e8e12811f01346628e27043623aa046c18b00af097c04680570e2a001c01f81850646023c01f8976811f0c3448183011f76050c0a38901094a013202bc08d007e06141918177142e41ac1808fbb018a04bc505805714610236003803f04be278c5598a34808b07044b1400f801e0c8c3b2400f84be001c007804507ad01366ac82991cfd01161908044801f0c8c01f804d00963cdc0c2818b200202340a384b9099a37346ad8e81001e38a2046c0cb0316039c84e890502bd02160ca89cc80ab0624544830712bd013608e80dd02a2475407c404b95c6012a01fc03f0802050c1918321009a08e4399404d9a6e0bf2025cf37225a1132022c0e7009900fe02a817d00be0994042808f01960c8c19080071cda044414c804b007e06243b28d85008a344c0cc86d50ac61c7c75f81df05b900fe7368c5b0ae218ec01f810907220f14022840d0a61012e04283230642001c132825f00aa023422680cf0095023619183211e6e013c025405582fa017c132808506460c84046805507220aa405a408d82fa02140658321011a066c05aceb51d560eb465d815307563aea025c2fb089a012c0c440a98ca602e464440858046021419180a90eca02d2054c25f010a023c19180b7053a384c054926b1c6a0094163909d1af5033e12f83231e7e0f5c83580c58272188431480b9853619da05bc323016e02d66bd82c71c6a08e40ba8cfa810b023c1918321057e097c0118299016e02144cd8f8d06024294935814511f235d410d8ca6810b0c8c0478023053202dc13482bf030a021480d8f3f1e7618a415a8189062625fc4c1897b00223f72042c323011e008c14c80b704be099415f8185128602d415a82b1089a065c18980850c5209941918321017208ec0e48cd702fa40ac1e88da0810b097c011808f053202d41328323089a0ac415a8197016e0afc19080b9039205f402f83630ac6021205bc0e70db61d94180901b016b0c4c4c4408f811e02d419182bd1a7d023e69983211a96023c0738d2302e608e466540b58642352a054c25f2145023e1908d4b1a420c8c6714045808a361202ace6d1d6e198c75f404d85fe0a2484e404b8c061f3a022c2c11c7d00fe2b8867c8047008c08b80078046001c6bf803f19fe02a40b78221197100fe9208ea700fe008c08c8c4f1972057c05a80b309d63a740ec8e54804700fc022804b1c423bfc0118cff000e35fc0b78384809701142698ea7078e00fc75081191a8a4cc42078411071e0fcc75283e3011e033479b840302ad008e02284d3007e3a8401183710702495474e4023808a00fc0258e97009a3a7477f803f1d42001c6bf8421243a01fc0118cb901d20d2c0038d7f0232351406a8107005e01041c98ea901a63954191823d047202dc6328e8c809b00fc269811924aa0e3c998404b808a134c03f8cb919823a7419b80e8808b00fc750804b1d2e04646a2840f1d4a001c6bf804d1bca2b4c0b58e8d047a009c02281ff042e2382026c03f1d4204646a2840f1d4a0e140258e97007e3a8408c8d45081e3a9499880071afe3a9c27588e103fe05c405b831f1d19012e01f8119066e4cc201fc03b007e379419e84d3000e35fc08c8d45020e00bc0208ad302d63a3411e8027008a3f7c01f8de5000e35fc0b18dbd034a3a74753837506f63a5c0d68e92808b073c1e0403f830a00ee0e980071afe046401d8de515a6058c0b58dbd1d4e3a3401f8f2b017a10cc0b08e97047a009c6f28e9d000e35fc08c8d45020e00bc02080cf01a622ac75486d30dba111c14788ac807f001c6bf8de515a6058c8218dbc807704ac0e98e9d023235140228ea508263a4c1c88ea7007602ec02f8e54807704646a280451d4a104c7498391067e1074095847f03a63a740038d7f01aa041c017838b1d2e0dd401f857300761b7402580b6807f074c74e838b1d2e0dd408c8d45008a3a942098e9307220cfc20e812b050e11fc0038d7f00aa0dac0a28cb9007e38641d3839a807f0dd41c880071afe04646a28107005e01040268027007e3a3415f80d31cd619cc754403f87220c7c0038d7f023235140838e6b016e0fb401f8cfe80ab04ac08c80071afe36f40af816f018a08c4023805519fe0fb4735404583a63a740038d7f02323514083802f0082051c0a98dbd197205bc0b880b51d4e33fc746838b06420c7c74b80271cd60dd40ed86bf008a1b7420e83ed0ae5012e0038d7f02323514083802f0082012c33980271d5202ec1c18d9283a70e540e98dbd000e0d3c6bf41d3a356069692f81a4823304641dd811903c63a7406680071afe04bc0b781711d4e33fc74684f102a2325c0e941e38232054475281e3075e32e21edc01f01f1033e11e8245019e009a1e9c1511ac50eee0a18dbc869f05bc1dd4221828a36f20f1c14f023106960038ad28233001c6bf8de50232001c0a58ea5029232e4569925f075e) (ReplayFast.packedGroup 6 0x464c0c284bf018a27a2080cdcf1c0103ce25f84b7137603cc2f684bf0202060c27c8435088904063e38d6b097e03cc3af40f59aa63b142088edc81e717b425b84bf2326039c8fe84fd1f1d03be07391fd06e503361cb80cd0091034e68784db1a29023e1d18359083e46ea042c2f71232020c484407d9e82159c2af816b0575019600586b080a7041c069404f81ea03cc047810100a6013c79b818b00ca262453c861100f21b843ad8a630f0212d439884bf14aa44544f140658316023c08080f31e6e07dc032819515e2270c13e830701dd01960c5808f01e63cdc07a85ed00a601940b9808480cb12e40c581f70d0e023c0798f3701ea16ec029804f0eb6090c43b859f0c3e126c09780651386264c76d839f0bba1e042848f9280cb07dc13e830700fa0bd45528727073e1774032418b8316023c080827681eb03cc047810100a603d454281970ba240949608243076e2bfa0cbc9cd0316256c18381f704fa050459487a709721b843c0878b1e4e1bf438582f5043e29f415140f5811e03cc080804f0b9a062c9608a110eb63cdc07a819514f22bc40d589c2832b01e44d7817314c503d62468079128103ce0478101009e46bc5468053009e3ee40798fb9011e0404029804f0eb618443df40f38eb640941f3804f011e040470d408f8692023c07980f51e6e013c3ad818b0202014c1f388e11de626f424681ab14e5023e07980f51e6e0404029808f08aa020c6a48a72811f0ab402780f501e61d6c02981950c223cdc0478364832b013c07a80f30eb63cdc08083e481e703cc07ac4bb05b503ce0d680f3009e1d6c07a805302021844041834914b903d6079805301ea46bc8ea84b90c22281a07ac18b01e6040402980f51422184422a40f593b224040b9897c81e70404079930123aa065402984b910e903ce16d8101031612e479b8a59034a269a06bc313038501f613e8df303ee0c1c9b74065860e31248c5405587de35a2029c04f01ae038c029806505ed014e2f6804f01ae038c1ea804f05ee035c071805300aa062c1f0807c811f023c0ca40d780a612ec923827d009e015479b818b01ae123457781f701ea03be09a927281af12ec92381852332015479b818b009e0d1c06b893d094e3bcc077844f1d1e4c6c06e40d7868e014c25d924704fa06140fb80f506723d6c3c3405380aa3cdc080818b009e297c48d8a7500a6038c25d81850422491a029c04f02023cdc53a818b123617241a3805514be129c1d086910f7a06840118189061e083c10d91af0e5a443417b86d10e720f541358f9d00a6035c07940558202013c02a8a4100aa065a06cc4ad1dbd01560278a1105ee1774350859f09723c3c30f849b025e16d492391d50202062c34881c1122a49f406c895f15120154284839f0de9070602784b9248e062c34881ad01b20a444af41ad89720b6a0cbc04f0316248c25c80f5004501f679b804f00fa2a5c4ce8aa280fb013c2568f37056e01f46a8893c80fb1a1c0fb85dd1e6e013c2028aef18fa01f2032ca11009e46bc0c4819703163cdc0d68a971246019455141ad9e6e062c02791af031206b45778291127906b60c58f37009e46bc0c485af034b05cc24641978202013c79b83f8811317940444195944606945118f3f143e065c510819507f627aa0cdc30b0045065e0ca8197143a46bc080896d13ba28440c58a03035612320caca0f032e28740ca91991441065651181951e7e287a0cac19b032a280a0cdc4a908a619240cb8a1d1446178c4f583171fd6106c50d4197944640c40cb8a0f1446066c2278011098a280c4f583cf0ecd066e5118319032e283c51185ed139e286c0cd8a1f0af215447748457034b406c4fb419b9e7e288a0ccc01106e5065e5118319032a280c51186a9139e27dc50d89eb0e92154450f804f144220bc4cc419585de288a0bac46906e505ce183802282df03dc024416b85c20b7c024410f9cf20822086c10d021d058e0ee81cf1c99057e06a867c81130814044824904a1050657f8079165104e62cc8d9e823b01fc125406b80d60cb2028c1fb045a167402841199ece15aa08bc117028a0c0208bc117062a00fa08bced1044e150483540f9824a4b1a074caa71142252206ec1910a0903560c380bb07be0f7402340cf893e09a40c3832f0197061c00482e705ca032c12792270175032e173824f04e9031692f875e80c7018c27a80d109ce49dc279849f089e002425b8b0515c20fc48058ef30ed62cbc35b911f1562215c59c40bb842e1412059c0bb016632fa05cc4f309ee064205bc309004502d627481d880a7129c02940a9896609ca047c3130281023618e81c480af0784206403d80da00f201fc03f064d012e2048cfa808b055c2018160807f001c194400f808a015a003c323011a0ab4003851f0095001e0078007007e061450b8a0b0946023a007c0070646003c04682ad01521d9438a8321139e00fc0c282571526285c5148a31016e02e44f78143056a18a44e085f91459001e046871504be001c01f8185016a12c404740b9801e032c1908733192e49bc79d408f816e0c8c046876513161c5400780cb0642023c5b38f3b1e42325c93740b7864602340078151056a18a479d40b593b60c2c481408f9d762d9c6d287af184d023612f800f000e00fc0c283230642023405b80451f1a444c55b926b0286)) (q (ReplayFast.packedGroup 6 0x1b3c35f800323c1015e0138d231a8600cc65240538376244418488ee8083051c0c2814505ae33b201ec185100601cc0708007033a0c7c01e89cf107618a432991451a0238741c88caf126e01da01ec07308960b8c01d812b000e067418f803d04960d0405f82e50092043c1c8811d0a760a8a01ec0730db619b4338812b000e009c070819d0c1a0c7c16881e500a6060402483c5007a015c66983911a5a03b46d6804080a707947c6830124820462020c2db1d6a3afc6a5804100a503b624e81070a3a03b4356824c80ef047415c4073830201dc095808500e60b9423f4085869a349a03bc19d0256001c306831f05c60b7c38a8027029e02fc02483c50722315c0d281630682047429d9131014a0d9c03b80852322332208ec341040204741169263004248720d2c39119a624dc7a088d502a211e20a7c2df0256001c0ce831f049606041e28c57029e24da0cec1f303020b0a0cdc2bd0eb505ae0ff816b0336257a0b5c1ff04be009c0b58a9d165a069417b9079096619043ea85f10e7e03320b5c16b03fd035633980d4832f0ab41348d6504c204ac143836882e705f40c0804882e316e461288c4823f0d7415d403980724082085c1d1021504361868307048501f62e7827103f61794953853b0fda047c03e9348810f04345288249033604345288249010e05ae05b8188821b429456f4089863201b2043c931010e0222066c3470c460ed40ce931881130bdc1248a8f125a05549668ad0810f24c41388089010e038c1178fcc810f02244988249010e2b4481092390fa9022649882711b122b7a043c271219e06cc0668a6b05c207c2036c087205e273c345826900da25140f384f1011248b419d8341004246f2083c95502e22482043c83b05ea191481780eb098217ac94389cf0d52043404380110316041c15f8253032e05ac121907f04d505ae09a8dc11b920c4c2298204820f0a240b5822b05420fbc0b981eb14122bd413f810683d741fc70841738e4a41fc52f416b8b7205ac0b98999148105ce39285b90aa21abc4cc817282d704d42548dca810f0bdc22a81eb02d6020c3928a3f111a293a036c5eb139e01b40398087195d079e2f59287139e182c6ee860d03ce0d02086c6a9030a04320ead06d060a417a086c1d502190bd6314931285b739b48cf8d84832309a40c28fad045e0cba033c18500cd053e070803f029e11b4023414f9afa0f4a091c19103c503860c2844b02a2053c091803f05c619b433880e10d1a1ab416d42d5895a12cc11242af89960b6a0a7c2d502a2053c59e8f3f055d0b560a18151063e0bd426782d485eb050c0a7831f000e132c01380231d023734663821900f6375a16dc29b1dd50b5624b844b1c1e0cfa064c0c9072a011a0f8cf7b044e29341368b0f072e07c2163ca4503c216e452a82c711c203144cc8a62858f29540f0907909661f543ab87250cba17a41628a4485870e640968048809f013c9034045809e0112007c04f001d07ae02781ea8527013c1494253809e094a160c04f14590afe02789fc857b013c24842bb809e190a15bc04f06a103a602780e8856b013c20142a9809e2c82151c04f07ad0a7602791688537013c38d428f809e19ba144c04f18e50a0602788e684ef013c5974275809e238a139c04f141509ae0278a4284a3013c4ae424f809e2ab2124c04f15b9090e0278a868477013c5744239809e294a11ac04f160108c60278a16844b013c58e4221809e27ba108c04f1469083e0278a6c8413013c59b4205809e28c20ffc04f1681078e0278ae083c3013c54541df809e2ce20ecc04f1561074e0278b3e839f013c4b041c9809e2a0a0e2c04f1609070602789d28377013c49941ad90f641dc85941a5830a17941404013809e06240d581ad010625d44b3801305860fec4b24013831206b40418965034a004c0d589670376070447b8873098219644b7836d1f490706027901912e906ee0278189034a06ac0d6808312ce114c4ba8ee701d6130477284a911ed004e0278189035606b4041896708a625d40d28971002216e4009896b12ca266477384c111ed004e0278975002625920d6c18912c606ac4bd80fb260a1d6402786b320f2261a0d5c1ad12f2013c0d6818903561d6c4708987095e07044c181a5037616fc2e3898111da4cfc47b8767078e09c46d841bb809e06b40c481ab0eb623844c384af0382260c0d289990375070602789870e6e25e20d6c04f031206ac470875b010625d425781ad12e21cdc4b241ad831206940d681bba67e23da0d6c04f0312020c44389748357062494a81a59312020c4bb419981f205820c5d25f24821412079c04f01e612cc48640f3921e062c48180f305de2402079c0f3121223f485288fb026a4b0c3b687930316240c8c288ff0632273c6f8890681e7013c0c58903030a24342dc80f3120223f42f58319252a273c47f83bd120d062e4878199121e4bd40c54199833224220c5c18b009e23fc48683fb11f9066647e85eb1e7e013c486890b2022240499283fb11fd065e0278b371b521c920cac04f0979064602780fb1469042e020810b129d03360be82250199062e79f890a830739ec73f840f1a7d05ce5478a37010627920b5c6530375022611a80892459018e0318216825f13ac273819081e703cc2608198820f446416a40c5897e12dc8c980ef096e) (ReplayFast.packedGroup 6 0x2c62f6877a815f0aac00540ab9862002a054d2a70015028e3f6800a813b461400540979002002a04ac26d0015023e7d6800a8117179400540818b9e002a03bc3df001501d6306800a80e713345af40718746098c63d848880df01fc028406d879e0f0a035c1ef00d501962ef808e809f12cc0274063830e018a02fc68d0535012e13482ca80771f347ce8f6c8017019401d804b155602a4032803b0016012c257805f145e1fdc4ad8345068e4264594405f80ca002c4e682eb1b5a019401d804b095e002c13e830911ae234c512867b0e86171409482f303fa1f5409881330b1e07e439f8aab1b16465c33f8f25249a0ccc361879a80170194005805f15fd002e0058a8500cb019479f82f680cb0e94032803b0096134c470900f147d019602584d300ca3e7c16781b70991019617a90e30076012c26988e1098a017c8078a9480bf0e1c01d404d830a00b2025c04b0099016e168802c80b33e64200815a80970224025404d807601341c38afe809b002c025804d00862a32026ca85139a36b401d8309009a2b6c2728454809b017c032805b07e200ec254804b030a031422a804d0d0601647e3876b0ede1f5c0a089cd079a433459a895b06fe1e54546406580b60fc401d804b030a01340ba8a8d00ca085c036840107fe056a036d12320d50196025818502ea0134546846b08ce06e202fc04d009643ac38a8a8c805b00b4197405b809603140268afe80b32aac026d29500971d6c79f8b168087304400086988077074c85281c91e7e0bdc17582c080630b9c0f78001000e099c82a805f00b601643108629072e19d2017c06d099100b6000803e803f14046d5825c801f01d4039400b836e04fc1678206800308f4016852b0002003c11b804d00460c74003825f0802007c04b800b17da30645cd8c8d01560744021401f82423dc439a8030801700040f4831d04be003c20081bd0a2e09a40168237009a001c00f8d291a6635540b281d11a46356c7c78f99087e1104038841d1a9e15241bb8f390b02357429a866300161e642ad401f800e003c200804d012e00b4134825f047e08cc00f800103d20c740de83150a5608dc017803b1bfa39240b281d11b923b9c7c78f99087e1104038841d1da6152479c85811dd20de4032403b80460a640178401012e14ac296803b008607446db8e4b1c9a3e6422085250a4e0cc2021c2990086118422d842e808700bc0818fde807700bc01d85290c25007e20080ab015e34ac6fd91f9003e2eb407f80b911e100b6000800f03d20134011831d000e33cc5be825f062a10040de8ccb0532010c68b802d1a5601bc4d840438242042485487350c7606aa018c02524d500b6017852b0a5a347429488b4801f097c0218007009a36cc011831d04ce09a418a8237047a34ac03b808100962f9c5f58031195237646798455001e03cc01681d1051a084c16c810b0e2e1b2c07e80a306aa1e7a025cd2b1b6605a4651804b19ee00b400781d1051a0b6431e810b0e2e134c37580fd1e9a071c1ab8d0a810334ac2958db31ae2329c6bb802d03a21d7c04083eb09a613b40bd8da10dce1af421a8d94810300b47ef84d307c101de0038043047a34ac295823704ce01346d9800103d20c7403b8d7119b6329c6bb8d9d005a07440408fdf07920d6a040c37107020e0c1bd80491b42223c6c681270a52374a03bc007008608f4695852b046e0c541348267009a36cc00081e900460c7403b8031195237646798dfb08aa003c01686cd03a20a3468986f11a520dc40b740778a5605a4651804b19ee34440168455001e074414686f107b218f2021c0c7000e08f404e8d38806308dc66a4001800e000418e803105623ed4021840119a9010e0188001000e008c18e82b11baa3ed46ec804d03ae0a5c02182d9080236ca021c18d0bfe1c5a018c02304be0c6418a82a28003097c000831506320212000c031063a0ac403b8043009a008c003823d0102017c200814906e20002018c31d26a1000629581d70062045435c8001031d02161518022810308f418e800706c20ac203bc23d000e34ac12f89b1015601be13491f9003e020469c840101fe056c29e8d1a80031bb447a82970436000404a4043809a008c18e82371c0a010c134823d00de33d40b480851aea01c408d81211a6201dc712802f053203947cc852d1c5238ac220878f0a923ce4789407780ee33d2042c1691aea3e3c03bc1651b6901d6086818880e70aa40c4406f815608f467a404d863a001c6ef806f1d0208f467d81651b76482c18e804d196a05340a48182809b0c7461c80071bbe0c6402684d300de3a0441c82831cf6135c73f80b519f605944fa8dba809b0c74003804d00df08f455e404d863a001c6ef80b1009a05ec37186cb047a09a467d80a302ca36ec74080e51f1e1e3c22182a4809b022c200893880573b64757401d803a195c180813b1f1a00fc09b807505ca0214023804d0055015e13b81cf03420702020c277039e08940e0829103b100ee6ef8dfd0a5a380a002c035000a089c147400599863ae47308e7d1b46355c0028ea2806704f479f8003827a01040c2803d0006054c03782231bd2365c1574003830a00ec0038027027a197c02080e1007a0b5c19f837107320e446a680031cee3a0c6dd8cb503ba17c40194003804e02cc0ed80570532044416e87190e3a))) (q (q (ReplayFast.packedGroup 6 0x1ad4852801909620f5487e402b80a60c34185897a805342948108018802300cc008401d806600b2008c02d000300040968011003a0e5413c847709da033c775401d8002489c04e4011800204b4913926501390006913801d025a09e4000844b007a139c854811d02010006096801d04f2004401e92270cda19c4014868f068600c40008d4705f204fc28e84e7022100a6096801d04f200f4913802909ce011c28e80010182229a014c02904be19b4338801d032a1a341a1812d04f200f4913851d056a351a014c01105c6021200ec12d003a11ec1c89265007a489c23c8029015a01fc4478a57011a01aa014c12d07ea007601e82e3003a032412e401d803a0b8c17286710cda489c658802b008e11c401c8523261a34f4014804f0b3a320493083af036a026c664404fa0f600d465e4039a44e00f465683b10756332405e8d1119020d0c0b489208057489c70a805f07220acc01c401d85c6013c096803d003a097c015404f89a60f5479580b101b1011e2388046807316dc089402b806a0142010d0210f9a3c9c3ea87850e7e0f5425885b906261fdc0bf90ab0b1e16549468039077207745ce40178032089400b80c5042207641e5801903c207142dd804f07e24c5c3e587b90eda02440fa81f70e7e073c2c482770ba642f200bc01903c2078c108802100561c4c387872305761e4c00081850626010c0e09171039e00b417282e7002e06fc1238245022a026c0728047050a07641c492f1035e077a00bc01703b100ae0c281e104220c4c13f805a802f1d1c3c2882706a60d640ef801724d9008600c81e3042219440f0802117f20712010c01903c20084389806e8043048c1088313004207641e58071096e078c3a3882706a601640ec83cb00420c4c03084ed005501c627886db1b0101be00c81e1042209fc18981e3210a440a00cc089245e3cfc0448019203600fc008819b1db90066044901b00220064139829d04760f5491784c91b363e6436d81051b8a37e40b280d28033406c03782391e7e0062037c08900de08c44108f3f040901be0448a7b041e40ec3b586b7216501b614d81951dbd016e02d910280cb022c05f80a301e6470a031c5eb0632097c03790f880c30c4c07d8d808017018c065802c80070434130800b015e000c801401f803e13fa028cad5004500fe01f8f3f0eb500fe1ea801a806b0c54018c301006200fc8368f21011900c601880050602207419581451976009c0118219027e051c1478eba8063416c01a803f0062014201ac30101d603bc0c28100803b11c4338866d05da0972002c203062200140ea803e800b001401a8311003a001c016805101a200c2028c007005a014413287150406349c10b8127190e0582028c30104ce1c540a5830300622c5200ec00504ca001c38a8311214a00fc83583011f1a18a409f813b003a349c0398064803b0c0409f800704ce429400e8f2102350016188905b00da0c44028832b1f1a0c041018061022e1c540c0810f21460c040a281470286080c073865f027e0b940024051862201440c0810f00e2079401f40719f1a0c041018061a4820182028cf8d06021c54101805080db0c44852905b1f76133201ac311006a0cac188830104063c840908035005901461928cd900a10196265810080a3019419240359f760c440038715214a06141808181028a043c02890a3039e133401a406b8be2009a032c06b00c1009644a910b0d4500860c280c5096e00941378021014a030c28040258ebe09bc0128e7120a100ee1a384b30765006600c90a5203600ec036806500e2179c32c92b30ed64d5c15f4065a03600ec032806d214a04d400c8071010e114c15f4087a14a00447738dc9020e306c0c5836f1a2e3b4c1df8edd09e23e64993406580ca01b2038c083044101b601d90a504a500ee80d803b00da006404189f320fe281432c85e7110901b600c89e70077022401d875a80cb00643ad813507e212842438f9d0eea0f54809403b826a129401d89a48033406c032808901c601b42dc8019026a24a200cd0a5003101b604380650112038c0d68a0880cb08d403280ab0411019612785db0a1642941218235026a16ec1d083cb00ca17ac04387c501c612b442c80710eda095c3a39377063201b40d4825081570e8485282430cb2179c12782c50eda3f1455c80e30f8a021a04ec10d00e9006e00d81850036130408680ab013a0dcc05a847b025a00b200dc3191e7e1d6c05c801b098a3e64086848f065649042568b6680370c6401f80b9098a467c06f801b1a71037e0868129063e040c06f921c825302e408684c5243e0caa081c323020502e618c80b88237132c08d8d0281cf039c182909c824f416c090803e81d3127c0db80e882430754046411d8002147208dc84519e104665378a19132a253200ac4010029045687d822726ca04e2089cd4300e903f643d89f90c35026604c88b8801703f4005893a82230964265400b832e002a06ac0d500150436134800a80cf019c005407d80fa002a085c191001504262f6831a80c7018c00541078bda04ba081c1a70015033e067800a8197032c00540dd8bda037207fc15f001503f60cf800a81e708a400540ed85e2002a072c5ed022503862b6800a80130024005404b8096002a063c22f001502fe7c1800a81731df400540b59aca002a059c5ed18b1) (ReplayFast.packedGroup 6 0x9641538036801f0614003400d80020432004c001000e003c0068009002203fa006c001000e003c086807500ee0614146800d06e613cc00b8d27012a2d4c00f8007030a05748988014801b001c000800f021a01d40758077030a0a34016801916a6049400683db23f1003600380eb030a00b4146800c801f001c0c28017001e01a40968125042e2d4c00cc007000201f2007c01703e60a3400782e8802f0134003400f8002001c0c280d5005900360cc815c800f001400c800f002e1c54003807311c2403a003c01700461c540068007015d005e01a800100460194052400f801a0014007818900460c241868071103a00e2007c001001a001438a802300e20c2c0328038801b000400280190962000c0328035005e024402287f7007d001e0008064800b000400280e1006a02aa002c001000a020404590bf0a76023c05480f303da05cc876807d2385001600280070e2a02aa003c005000700040218002800b0004002800f00ba00240204005801e017402b809d000a00d405240058002018402f864b009e0b4c13d80530b86142404f809310321e1c29787090e0a152c2aa854f0df61c347938059012e06fc16682c9000a016c003868703ee0a7c06d86c1043e08740c9825b066a01ec006400f80ae027400d801700c2014c027805f10321c14386800f01ae016a00dc07900a2029412a8019017a114402a4017813a01e4028804f00a60fbc00b868700b60954020401780c2194420e827b0a121ba48d1874b0e0a155c87a854b0039003e00281c2800f013c02d8053014a424a000c017006a000400380a50045001e00380430172001c0218019006a21ec3ea8785001e006c03980070086006443d87d50f0a003c00d8001010a2654015401b800e010c00c82e3055a026439b400f806a001c0218019001e03c400080fd006602244ca806a801f001c0088bd88003001c007801b00020064259820b0b7221ec3ea873f0e8e1e145ed8021014600c42ee900f02aa098c050845f08b6059a010c001003221ec3ea873f014e12cc2dc86830a120d1c066803b076a095c2ca858d0751003e000800f04160082007c001003212cc2dc825f0d261f5439f87470052011a000c4b3004a001c0c2804301a200b40138087001e00048cf808911220c240c58cfc804f001c0c2802d05ce010c23480dd034603e48368161013602cc142838910d21e42012c4b3004a16e4003804300321a4c3eb86b507aa3c72012c41d000e009c00c818501a200b400882e70346062c012402787aa255c810400f84aa0614008806f0211001e01a8007002e01c403190790fa61adc88a80b0800f003c00b82eb000e02340138a9d14ce02b2013c2eb015e008a003c007010602d2007c0350026003c1688035000e009c00b80b720f21f4c3b992a30161009e05a8070802f001c2698035002d003e0268007803248bc1ea80d900320f549178007004e175c200800e804f01b42478ee0801f003c6fd400782fa06040038153028e05440138cbf1b8e354c011807b1ba249a473b81cb03ba00f40248ee3072603d2007cdc702ae059403f8d108007003c00140bd801e03a205cc00f05a9015e00780568083003c02040b5801e05aa058c00f058d019e0078066815f003c08f40ad801e1efa03cc00f00f102ae00782ba814f003c42440a5801e0a8a051c00f117d027e0078280813b003c13b4093801e09d2048c00f12ed02360078a328113003c52a4087801e268a042c00f13e101ce0078a4480e3003c544406f801e1342035c00f13fd018e00789e280c3003c108405f801e07fa02ec00f03c5016e00781e080b3003c0ef4053801e073a028c00f0389013e00781c0808f003c4c94045801e262201fc00f11f100e6007895e8067003c49a4031801e2a92017c00f006a00c40178a45132a27c2017c00f003200c478687d50f0a171c01787cd1e4e1cfc01a830d09620f24792900f0cca0e740bc892706fa00cc4708a888067024c1cf8f0d0faa1cfc2e38bc30f0a1d1c3e68035061a1a0c01988270bba1a547d183530a96083455d92db0e4900ce007803510ba0a34070828b14f2009c64185908063003c00c8021006a00ac14684b10b8a0a8c48e86970faa1d1c018867f0b1e36bc0fe4031806205b433240318962171434b87cd1e4e40740b28664805f095c131810c8057003c49240218b8a0064258828d04be01944d287d50e7e1d1c01080299e4a0734048809f022900860078019124a27c401a8a45061200840324019801e0064017875b0056089454f8029137224b40014029801e0b54112802b068e0c240b880648033003c0148018805f00d40078a6e80571d6c00c802b005e00c42e980e1006a003c4dc8a6f05aa003c18485b90d2e1f5485f873f012237fc54f4031806a003c4dc894d01c229bc01891711f860902018c00f12850076168801d0cf900ae007801900562c2a017c00f161500ae00d800f005300d408c401b85c606cc86781b1056215c407b804900ba2caa00cc225001f406c007801b01120852007c0232062003c18c901b005d003e18c800f005205dc17784c5071a1d6c01f90a5003212cc27190230eed00a600782ef098a0e343ad80ad014e00fc014922f008a1c440a58492805301fc9178158801f018c8528f3f001e429400c901b005600a415b82ef20320a4a014c0290fae)) (q (ReplayFast.packedGroup 1 0x2c0018009006a004a001c00700020014033800d0002001c0078fcd018e01d405d839905c20b7c38a8003055a1404045810b01da16740258295018a) (ReplayFast.packedGroup 0 0x78001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27353 : (runProg 6 (evenMask 217) (s27353,get4 s27353 0) p27353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h42 h47 h58 h63 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27353 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4290,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5481 u91 91),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u121 Z2128 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2901,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z206 65),Z4610,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z5581,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R (R Z6672 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3105,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z543 u91 91),(R Z5094 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1497 u94 94),Z5835,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2504 u128 128),Z7003,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3547⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5334,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1836 4),Z6110,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2717,Z7259,Z2717,Z2717⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4338 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5497 u91 91),Z1103,Z1103⟩,⟨Z2198,Z6473,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R (R Z7545 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z290 15),Z4664,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1311 u58 58),(R Z5739 u103 103),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z2349 42),(R (R Z6712 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5142 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),Z5855,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2585 u58 58),(R (R Z7052 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3589⟩,⟨⟨Z882,Z5388,Z882,Z882⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6178,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2741 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4386,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1165 87),(R Z5539 u103 103),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2234,(R Z6550 u94 94),Z2234,Z2234⟩,⟨(R u121 Z2979 121),Z7613,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4692 u63 63),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z5796,Z1349,Z1349⟩,⟨Z2430,Z6874,Z2430,Z2430⟩,⟨Z3357,Z7797,Z3357,Z3357⟩⟩,⟨⟨(R Z651 u79 79),(R Z5171 u63 63),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1703 65),(R Z5872 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7128 u94 94),Z2660,Z2660⟩,Z3677⟩,⟨⟨(R Z938 u23 23),Z5406,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1998 u47 47),Z6258,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7369 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4520 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1211 87),Z5564,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u42 Z2256 42),Z6622,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3060,(R Z7682 u47 47),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z421 65),(R Z4728 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1432 96),(R Z5816 u63 63),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6926,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3430,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5192 u63 63),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1794,(R (R Z6026 u64 64) u128 128),Z1794,Z1794⟩,⟨Z2694,Z7180,Z2694,Z2694⟩,Z3724⟩,⟨⟨(R u68 Z999 68),(R Z5429 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6334,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2833 117),(R Z7447 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R Z5485 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u42 Z2140 42),(R Z6410 u94 94),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2908,(R Z7509 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z214 65),(R Z4619 u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R Z5585 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u47 47),(R (R Z6685 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7738 u47 47) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5098 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z5840,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3568⟩,⟨⟨(R u96 Z804 96),(R Z5339 u63 63),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1851 68),(R Z6130 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z7267,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4352 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R Z5501 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2214 u47 47),(R (R Z6490 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2938 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4671 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1322,(R Z5748 u103 103),Z1322,Z1322⟩,⟨(R u42 Z2354 42),(R (R Z6792 u64 64) u128 128),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3260 u128 128),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z5158,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5859 u63 63),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2602,(R (R Z7081 u64 64) u128 128),Z2602,Z2602⟩,Z3595⟩,⟨⟨Z890,Z5393,Z890,Z890⟩,⟨(R u38 Z1928 38),Z6206,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2745 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4396,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1174 87),Z5552,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2239,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4706 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,Z5800,Z1363,Z1363⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6883 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3376,(R (R Z7811 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z683 78),Z5175,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1741,Z5970,Z1741,Z1741⟩,⟨Z2665,Z7143,Z2665,Z2665⟩,Z3686⟩,⟨⟨(R Z967 u91 91),(R Z5411 u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u38 Z2032 38),Z6286,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R Z7391 u64 64) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4542 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5568,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2274,Z6634,Z2274,Z2274⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7688 u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4732 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1444 u91 91),Z5821,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2482,Z6937,Z2482,Z2482⟩,⟨Z3481,(R (R Z7848 u64 64) u128 128),Z3481,Z3481⟩⟩,⟨⟨(R u15 Z710 15),(R Z5319 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1814 u103 103),Z6038,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2700,Z7193,Z2700,Z2700⟩,Z3735⟩,⟨⟨(R u68 Z1008 68),(R (R Z5457 u91 91) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2081 u103 103),(R (R Z6346 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7458 u47 47),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4311 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,(R Z5489 u91 91),Z1082,Z1082⟩,⟨(R u42 Z2151 42),Z6430,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2921 57),Z7520,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,Z4638,Z228,Z228⟩,⟨Z1293,(R (R Z5724 u63 63) u103 103),Z1293,Z1293⟩,⟨Z2334,Z6694,Z2334,Z2334⟩,⟨Z3158,(R (R Z7745 u47 47) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),Z5106,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R Z5846 u63 63),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩,⟨⟨(R u1 Z825 1),(R Z5370 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z7274,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4356 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1128 u94 94),(R Z5506 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2219,Z6514,Z2219,Z2219⟩,⟨(R u121 Z2942 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4679,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1335 u94 94),(R (R Z5752 u63 63) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2362 38),(R Z6826 u47 47),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3319,Z7783,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z611 15),Z5162,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1659,Z5863,Z1659,Z1659⟩,⟨Z2610,(R (R Z7094 u64 64) u128 128),Z2610,Z2610⟩,Z3620⟩,⟨⟨Z903,Z5397,Z903,Z903⟩,⟨(R u38 Z1942 38),Z6218,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2751 117),(R Z7304 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4408,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1179 87),Z5556,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u42 Z2243 42),Z6570,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3015 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z384,Z4716,Z384,Z384⟩,⟨Z1394,Z5804,Z1394,Z1394⟩,⟨(R (R Z2453 u79 79) u103 103),Z6909,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3415,(R (R Z7822 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z691 78),Z5180,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5990 u94 94),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2671,(R Z7160 u47 47),Z2671,Z2671⟩,Z3710⟩,⟨⟨(R u4 Z978 4),(R Z5416 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2039,Z6302,Z2039,Z2039⟩,⟨(R u117 Z2784 117),Z7403,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4552 u63 63) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1223 96),Z5572,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2285,(R (R Z6650 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3094,Z7708,Z3094,Z3094⟩⟩,⟨⟨Z440,Z5080,Z440,Z440⟩,⟨Z1469,(R Z5827 u63 63),Z1469,Z1469⟩,⟨Z2489,(R Z6943 u47 47),Z2489,Z2489⟩,Z3498⟩,⟨⟨(R u15 Z717 15),(R Z5323 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨Z2706,(R (R Z7201 u64 64) u128 128),Z2706,Z2706⟩,Z3741⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5463 u63 63) u91 91) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6354,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2878,Z7470,Z2878,Z2878⟩,(R Z4185 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4326 u91 91) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R Z5493 u63 63) u91 91),Z1090,Z1090⟩,⟨(R (R u42 Z2161 42) u58 58),(R (R Z6448 u64 64) u128 128),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 Z2930 121),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4648 u63 63),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1300,(R (R Z5731 u63 63) u103 103),Z1300,Z1300⟩,⟨Z2345,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2345,Z2345⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7754 u94 94),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z5111,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5850,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2573,(R (R Z7033 u64 64) u128 128),Z2573,Z2573⟩,Z3582⟩,⟨⟨(R u65 Z851 65),Z5384,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1864 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z7279,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4366 u63 63) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1161 87),(R Z5534 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2224,(R (R Z6532 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2973 121),(R Z7593 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4686,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1339 u94 94),Z5792,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2384 78),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3351,(R Z7791 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),Z5166,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),(R Z5868 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7120,Z2635,Z2635⟩,Z3671⟩,⟨⟨Z914,(R Z5402 u63 63),Z914,Z914⟩,⟨(R u38 Z1948 38),(R (R Z6230 u64 64) u128 128),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2755 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4416,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5560,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2252,(R (R Z6598 u64 64) u128 128),Z2252,Z2252⟩,⟨(R u121 Z3036 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4720 u63 63),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1415 u32 32),Z5812,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2469,(R Z6914 u47 47),Z2469,Z2469⟩,⟨Z3422,(R (R Z7832 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z700 78),Z5187,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨Z2689,(R (R Z7169 u64 64) u128 128),Z2689,Z2689⟩,Z3718⟩,⟨⟨(R u4 Z986 4),(R Z5423 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2047,Z6318,Z2047,Z2047⟩,⟨Z2806,(R (R Z7422 u64 64) u128 128),Z2806,Z2806⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4600,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R Z5576 u63 63),Z1235,Z1235⟩,⟨(R Z2291 u106 106),(R Z6662 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3101 u128 128),Z7723,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5087 u63 63),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1485,(R Z5831 u63 63),Z1485,Z1485⟩,⟨Z2498,(R (R Z6981 u64 64) u128 128),Z2498,Z2498⟩,Z3530⟩,⟨⟨(R u15 Z765 15),(R Z5329 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,(R (R Z7237 u64 64) u128 128),Z2713,Z2713⟩,Z3760⟩,⟨⟨(R u53 Z1041 53),(R Z5477 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2121 121),Z6372,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2884 u64 64),(R Z7476 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4291,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5482 u91 91),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2131 u106 106),(R (R Z6400 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2904,(R (R Z7488 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z208 65),Z4616,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z5582,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2302,Z6674,Z2302,Z2302⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7732 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5095 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),(R Z5836 u63 63),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2505 u128 128),(R Z7006 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3550⟩,⟨⟨(R u78 Z799 78),Z5336,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1837 4),Z6114,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2718,(R Z7262 u47 47),Z2718,Z2718⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4339 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z5498 u63 63) u91 91),Z1114,Z1114⟩,⟨(R Z2210 u47 47),Z6474,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2935 121),(R Z7554 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z304 u23 23),Z4666,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R Z1313 u58 58),(R Z5740 u103 103),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u38 Z2350 38),(R (R Z6730 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3257,(R (R Z7763 u47 47) u94 94),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z583 68),(R Z5145 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),(R Z5856 u63 63),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2598,(R (R Z7067 u64 64) u128 128),Z2598,Z2598⟩,Z3591⟩,⟨⟨Z885,(R Z5389 u63 63),Z885,Z885⟩,⟨(R u53 Z1885 53),Z6182,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R Z7287 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4388,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1169 87),(R Z5540 u103 103),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2236,(R Z6553 u94 94),Z2236,Z2236⟩,⟨(R u121 Z2981 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4696,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1352,Z5797,Z1352,Z1352⟩,⟨Z2433,(R Z6878 u47 47),Z2433,Z2433⟩,⟨Z3372,Z7804,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z679 78),Z5172,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,Z5954,Z1706,Z1706⟩,⟨Z2661,(R (R Z7134 u47 47) u94 94),Z2661,Z2661⟩,Z3682⟩,⟨⟨(R Z940 u23 23),(R Z5407 u63 63),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2001 u47 47),Z6270,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2760 53),(R (R Z7382 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4528 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1212 87),(R Z5565 u63 63),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2258 42),(R (R Z6626 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3072,(R (R Z7684 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z422 65),(R Z4729 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1433 96),Z5817,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6928,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3469,(R (R Z7842 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u15 Z706 15),(R Z5313 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1799,(R (R Z6028 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2695,Z7182,Z2695,Z2695⟩,Z3729⟩,⟨⟨(R u68 Z1002 68),(R (R Z5430 u63 63) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6338 u47 47),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2834 117),(R Z7449 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R Z5486 u91 91),Z1076,Z1076⟩,⟨(R u42 Z2141 42),Z6418,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z2909 u128 128),Z7510,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4620 u63 63),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),(R Z5586 u63 63),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2320,(R (R Z6686 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7739 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5099 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1509,(R Z5842 u63 63),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩,⟨⟨Z811,(R Z5364 u103 103),Z811,Z811⟩,⟨(R u68 Z1853 68),Z6134,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7268,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4353 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5503 u91 91),Z1125,Z1125⟩,⟨(R Z2215 u47 47),(R (R Z6492 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4672 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,(R (R Z5749 u63 63) u103 103),Z1328,Z1328⟩,⟨(R u38 Z2356 38),Z6800,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3261 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z5159,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5860,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2606,Z7086,Z2606,Z2606⟩,Z3596⟩,⟨⟨Z895,Z5394,Z895,Z895⟩,⟨(R u38 Z1935 38),Z6210,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2747 117),Z7298,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4398,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1176 87),Z5553,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2240,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2240,Z2240⟩,⟨(R u57 Z3003 57),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4708 u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1364,(R Z5801 u63 63),Z1364,Z1364⟩,⟨(R Z2450 u79 79),(R (R Z6900 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3382,(R (R Z7814 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z685 78),Z5176,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5974,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2666,(R (R Z7144 u64 64) u128 128),Z2666,Z2666⟩,Z3691⟩,⟨⟨Z970,Z5412,Z970,Z970⟩,⟨(R u38 Z2033 38),(R (R Z6290 u64 64) u128 128),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2780 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4544 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),Z5569,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2275,Z6638,Z2275,Z2275⟩,⟨Z3086,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z430 65),(R Z5073 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5822 u63 63),Z1447,Z1447⟩,⟨Z2484,Z6938,Z2484,Z2484⟩,⟨Z3483,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3483,Z3483⟩⟩,⟨⟨(R u15 Z711 15),(R Z5320 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1815,Z6042,Z1815,Z1815⟩,⟨Z2701,Z7194,Z2701,Z2701⟩,Z3737⟩,⟨⟨(R u68 Z1010 68),(R (R Z5458 u91 91) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2082 u102 102),(R (R Z6347 u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7460 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4312 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1084,(R Z5490 u91 91),Z1084,Z1084⟩,⟨(R u42 Z2154 42),Z6434,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2926 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u38 Z244 38),(R Z4645 u63 63),(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1294,(R Z5725 u103 103),Z1294,Z1294⟩,⟨Z2336,(R (R Z6697 u64 64) u128 128),Z2336,Z2336⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5107,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1565 15),Z5847,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7027,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3577⟩,⟨⟨Z833,(R (R Z5372 u63 63) u103 103),Z833,Z833⟩,⟨(R u68 Z1860 68),Z6154,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z7275 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4358 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1157 87),(R (R Z5507 u63 63) u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2220,Z6526,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z7586,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4680,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1336 u94 94),Z5789,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 (R u38 Z2365 38) 42),(R (R Z6828 u64 64) u128 128),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨Z3331,(R Z7784 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z613 15),Z5163,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u1 Z1663 1),Z5864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R (R Z7106 u64 64) u128 128),Z2611,Z2611⟩,Z3642⟩,⟨⟨Z908,Z5399,Z908,Z908⟩,⟨(R u38 Z1945 38),(R Z6222 u47 47),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2752 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4410,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1180 87),Z5557,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u42 Z2245 42),Z6581,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3026 121),(R (R Z7649 u47 47) u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z387,(R Z4717 u63 63),Z387,Z387⟩,⟨Z1398,Z5805,Z1398,Z1398⟩,⟨Z2454,Z6910,Z2454,Z2454⟩,⟨Z3417,(R (R Z7826 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z693 78),Z5181,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨Z2677,(R (R Z7162 u64 64) u128 128),Z2677,Z2677⟩,Z3712⟩,⟨⟨(R u4 Z980 4),(R Z5417 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u38 Z2042 38),Z6306,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2786 117),(R Z7408 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4590,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1224,Z5573,Z1224,Z1224⟩,⟨Z2287,(R (R Z6652 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3098,(R (R Z7717 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z461 u14 14),Z5081,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1470,Z5828,Z1470,Z1470⟩,⟨Z2491,(R (R Z6945 u64 64) u128 128),Z2491,Z2491⟩,Z3503⟩,⟨⟨(R u15 Z719 15),(R Z5324 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z7207,Z2707,Z2707⟩,Z3756⟩,⟨⟨(R u68 Z1016 68),(R Z5473 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6358,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z2880 u64 64),(R (R Z7473 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4186 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4328 u91 91) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z5494 u91 91),Z1093,Z1093⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z6454 u94 94),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 Z2931 121),Z7531,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4652,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1302,(R Z5735 u103 103),Z1302,Z1302⟩,⟨Z2346,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2346,Z2346⟩,⟨(R Z3205 u128 128),(R (R Z7756 u47 47) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z5112,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u87 Z1594 87),(R Z5851 u63 63),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2576,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2576,Z2576⟩,Z3583⟩,⟨⟨Z859,Z5385,Z859,Z859⟩,⟨Z1865,(R (R Z6168 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u117 Z2738 117),(R Z7280 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4368 u63 63) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1162 87),(R Z5535 u103 103),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2225,(R Z6538 u94 94),Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4688,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1340 u94 94),Z5793,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u78 Z2390 78),(R (R Z6855 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3352,(R (R Z7793 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z633 78),Z5168,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1694 65),Z5869,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z7123,Z2639,Z2639⟩,Z3672⟩,⟨⟨Z915,Z5403,Z915,Z915⟩,⟨(R u38 Z1949 38),(R (R Z6232 u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7352 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4418 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5561,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u42 Z2253 42),(R (R Z6600 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z3037 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4722,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),(R Z5813 u63 63),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2472,(R (R Z6916 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3424,Z7833,Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5189 u63 63),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1787,Z6010,Z1787,Z1787⟩,⟨Z2690,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2690,Z2690⟩,Z3719⟩,⟨⟨(R u4 Z987 4),(R Z5424 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2055,Z6322,Z2055,Z2055⟩,⟨(R u53 Z2807 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4603,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),Z5578,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2292 u106 106),Z6666,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3102,(R (R Z7726 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z512 15),(R Z5088 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1487,Z5832,Z1487,Z1487⟩,⟨(R Z2501 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3531⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5331,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1831 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2714,(R (R Z7247 u64 64) u128 128),Z2714,Z2714⟩,Z3761⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5478 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u121 Z2123 121),Z6374,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2885 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4272 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4292,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5483 u91 91),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u42 Z2137 42),Z6402,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2906 u128 128),(R (R Z7500 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4617 u63 63),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R Z5583 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2316 u47 47),(R Z6678 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7735 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5096 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1499,(R Z5837 u63 63),Z1499,Z1499⟩,⟨(R Z2506 u128 128),(R (R Z7008 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3563⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5337,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1838 4),Z6122,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4344 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R Z5499 u91 91),Z1115,Z1115⟩,⟨(R Z2212 u47 47),Z6478,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4669 u63 63),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1316,(R (R Z5742 u63 63) u103 103),Z1316,Z1316⟩,⟨Z2351,(R (R Z6747 u64 64) u128 128),Z2351,Z2351⟩,⟨(R Z3258 u128 128),(R (R (R Z7765 u64 64) u94 94) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5147 u63 63) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5857,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2599,Z7077,Z2599,Z2599⟩,Z3593⟩,⟨⟨Z888,Z5390,Z888,Z888⟩,⟨(R u117 Z1914 117),Z6190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4390,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1172 87),(R (R Z5541 u63 63) u103 103),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2237,(R Z6554 u94 94),Z2237,Z2237⟩,⟨Z2999,(R Z7620 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),Z4698,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1353,Z5798,Z1353,Z1353⟩,⟨Z2439,(R (R Z6880 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3373,(R (R Z7807 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z680 78),Z5173,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨Z2662,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2662,Z2662⟩,Z3683⟩,⟨⟨Z941,Z5408,Z941,Z941⟩,⟨(R Z2003 u47 47),Z6274,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z7385 u47 47),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4536 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5566,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2267,(R (R Z6628 u64 64) u128 128),Z2267,Z2267⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4730 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1438 96),Z5819,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2480 u64 64),(R Z6929 u47 47),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3470,(R (R Z7845 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5316 u91 91) u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1805,Z6030,Z1805,Z1805⟩,⟨Z2697,(R Z7185 u47 47),Z2697,Z2697⟩,Z3732⟩,⟨⟨(R u68 Z1004 68),(R (R Z5455 u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6342,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4309 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z5487 u63 63) u91 91),Z1079,Z1079⟩,⟨(R u42 Z2147 42),Z6422,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z2910 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z4622,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R Z5718 u103 103),Z1288,Z1288⟩,⟨(R Z2321 u47 47),(R (R Z6688 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5100 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1518,Z5844,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7023,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3572⟩,⟨⟨(R u1 Z814 1),(R Z5366 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6140,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4354 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5504 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2216,(R Z6494 u94 94),Z2216,Z2216⟩,⟨(R u121 Z2940 121),Z7567,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1329,(R Z5750 u103 103),Z1329,Z1329⟩,⟨(R u42 (R u38 Z2359 38) 42),(R Z6803 u47 47),(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨Z3263,Z7777,Z3263,Z3263⟩⟩,⟨⟨(R u68 Z592 68),Z5160,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5861 u63 63),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2607,Z7087,Z2607,Z2607⟩,Z3601⟩,⟨⟨Z897,Z5395,Z897,Z897⟩,⟨(R u38 Z1937 38),Z6213,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2748 117),Z7299,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4400,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1177 87),Z5554,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2241,(R (R (R Z6567 u64 64) u94 94) u128 128),Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4710,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1365,Z5802,Z1365,Z1365⟩,⟨(R (R Z2451 u79 79) u103 103),Z6902,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3412,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z687 78),(R Z5177 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,(R (R Z7151 u64 64) u128 128),Z2667,Z2667⟩,Z3707⟩,⟨⟨(R u4 Z973 4),(R Z5414 u63 63),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z2034 38),Z6294,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2781 117),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4548 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1221,Z5570,Z1221,Z1221⟩,⟨Z2276,(R Z6642 u47 47),Z2276,Z2276⟩,⟨Z3088,(R (R Z7704 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z431 65),Z5074,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1448,Z5824,Z1448,Z1448⟩,⟨Z2485,Z6940,Z2485,Z2485⟩,⟨Z3489,(R (R Z7851 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z713 15),(R Z5321 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1816 u103 103),Z6050,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2703,Z7196,Z2703,Z2703⟩,Z3738⟩,⟨⟨(R u68 Z1012 68),(R (R Z5460 u91 91) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,(R (R Z6348 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2859,(R Z7465 u47 47),Z2859,Z2859⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4314 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,(R Z5491 u91 91),Z1087,Z1087⟩,⟨(R (R u42 Z2157 42) u58 58),Z6442,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z2928 57),(R Z7522 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4646 u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1296,(R Z5728 u103 103),Z1296,Z1296⟩,⟨Z2342,(R (R Z6698 u64 64) u128 128),Z2342,Z2342⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7750 u94 94),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z5108,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5848,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7028 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3579⟩,⟨⟨(R u65 Z840 65),Z5382,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R Z6158 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4360 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1158 87),(R (R Z5508 u63 63) u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2221,(R (R Z6529 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u121 Z2944 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4683,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1337 u94 94),Z5790,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2377,(R (R Z6838 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3337,(R (R Z7786 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z615 15),(R Z5164 u63 63),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u1 Z1668 1),(R Z5865 u63 63),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,(R (R Z7117 u64 64) u128 128),Z2623,Z2623⟩,Z3649⟩,⟨⟨Z911,Z5400,Z911,Z911⟩,⟨(R u38 Z1946 38),Z6226,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2753,(R (R Z7319 u64 64) u128 128),Z2753,Z2753⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4412,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1181 87),(R Z5558 u63 63),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u42 Z2246 42),Z6582,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z3027 121),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4718 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1403,(R Z5806 u63 63),Z1403,Z1403⟩,⟨Z2465,Z6911,Z2465,Z2465⟩,⟨Z3418,(R (R Z7829 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z696 78),(R Z5182 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1770,Z6000,Z1770,Z1770⟩,⟨Z2681,(R (R Z7166 u64 64) u128 128),Z2681,Z2681⟩,Z3713⟩,⟨⟨(R u4 Z982 4),(R (R Z5420 u91 91) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z2044 38),(R Z6310 u94 94),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2788 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4592,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),Z5574,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2289 u106 106),Z6654,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7720 u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z5082,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1472,Z5829,Z1472,Z1472⟩,⟨Z2493,(R (R Z6958 u64 64) u128 128),Z2493,Z2493⟩,Z3505⟩,⟨⟨(R u15 Z722 15),(R Z5325 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2709,(R (R Z7214 u64 64) u128 128),Z2709,Z2709⟩,Z3758⟩,⟨⟨Z1023,(R Z5474 u91 91),Z1023,Z1023⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6362 u94 94),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2881 u64 64),Z7474,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4187 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4334 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R Z5495 u91 91),Z1098,Z1098⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R Z7536 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z277 u102 102),Z4656,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1305,(R Z5736 u103 103),Z1305,Z1305⟩,⟨Z2347,(R (R Z6709 u64 64) u128 128),Z2347,Z2347⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7758 u64 64) u94 94) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5114 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),(R Z5852 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2581 u58 58),(R (R Z7036 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3585⟩,⟨⟨Z864,Z5386,Z864,Z864⟩,⟨Z1871,Z6170,Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩,⟨⟨⟨Z88,(R Z4378 u103 103),Z88,Z88⟩,⟨(R u87 Z1163 87),(R Z5537 u103 103),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2228,(R Z6546 u94 94),Z2228,Z2228⟩,⟨(R u121 Z2976 121),Z7603,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4690 u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,Z5794,Z1346,Z1346⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6862 u64 64) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3353,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z634 78),Z5169,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1698 65),(R Z5870 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7124,Z2649,Z2649⟩,Z3674⟩,⟨⟨Z916,Z5404,Z916,Z916⟩,⟨(R u38 Z1950 38),Z6234,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2757 53),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4419 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),Z5562,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2254 42),Z6602,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3039 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4724,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),Z5814,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6923,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3427,(R (R Z7836 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5190,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1789,Z6014,Z1789,Z1789⟩,⟨Z2692,(R (R Z7172 u64 64) u128 128),Z2692,Z2692⟩,Z3721⟩,⟨⟨(R u4 Z989 4),(R Z5425 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2073,Z6326,Z2073,Z2073⟩,⟨(R u53 Z2809 53),(R Z7441 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4604,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),Z5579,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2293,(R (R Z6669 u64 64) u128 128),Z2293,Z2293⟩,⟨(R Z3103 u128 128),(R Z7727 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z517,(R (R Z5091 u91 91) u103 103),Z517,Z517⟩,⟨(R Z1495 u94 94),Z5833,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2502,(R Z6997 u94 94),Z2502,Z2502⟩,Z3534⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5332,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1833 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R Z7253 u94 94),Z2715,Z2715⟩,Z3762⟩,⟨⟨(R u117 Z1056 117),(R Z5479 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),Z6378,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,(R (R Z7482 u64 64) u128 128),Z2891,Z2891⟩,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4296,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R Z5484 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2138 42),Z6406,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2907 u128 128),Z7501,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4618 u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u47 47),Z6682,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7736 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5097 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z5838,Z1505,Z1505⟩,⟨Z2507,Z7010,Z2507,Z2507⟩,Z3566⟩,⟨⟨(R u96 Z803 96),Z5338,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1848 68),Z6126,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z7266,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4350 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R Z5500 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2213,Z6486,Z2213,Z2213⟩,⟨(R u121 Z2937 121),(R (R Z7563 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,(R Z4670 u63 63),Z334,Z334⟩,⟨Z1317,(R Z5747 u103 103),Z1317,Z1317⟩,⟨(R u42 (R u38 Z2353 38) 42),(R (R Z6763 u64 64) u128 128),(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨(R Z3259 u128 128),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z5157,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5858,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2601,(R Z7079 u47 47),Z2601,Z2601⟩,Z3594⟩,⟨⟨Z889,Z5391,Z889,Z889⟩,⟨(R u117 Z1917 117),(R Z6193 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4392,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1173 87),Z5551,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2238,(R Z6562 u94 94),Z2238,Z2238⟩,⟨(R u57 Z3001 57),(R (R Z7622 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4704,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,Z5799,Z1358,Z1358⟩,⟨(R Z2448 u103 103),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3375,Z7808,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z682 78),Z5174,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5966,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2663,(R Z7142 u47 47),Z2663,Z2663⟩,Z3684⟩,⟨⟨(R Z942 u23 23),Z5409,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨(R u53 Z2762 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4540 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5567,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2273,Z6630,Z2273,Z2273⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7687 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4731 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1439 96),Z5820,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2481,(R (R Z6931 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3471,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z708 15),(R Z5318 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1813 u103 103),Z6034,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2698,(R (R Z7187 u64 64) u128 128),Z2698,Z2698⟩,Z3733⟩,⟨⟨(R u68 Z1006 68),(R (R Z5456 u91 91) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z6345 u64 64) u128 128),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2843 117),Z7455,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4148 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4310 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,(R Z5488 u91 91),Z1081,Z1081⟩,⟨(R u42 Z2149 42),Z6426,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z2911 u128 128),Z7513,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z225,Z4624,Z225,Z225⟩,⟨Z1291,(R Z5722 u103 103),Z1291,Z1291⟩,⟨Z2325,(R Z6690 u47 47),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7744 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5101 u63 63) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5845,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7024 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩,⟨⟨(R u1 Z817 1),(R Z5369 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z7273,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4355 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5505 u63 63) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,⟨(R u121 Z2941 121),Z7576,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4676,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1330,(R (R Z5751 u63 63) u103 103),Z1330,Z1330⟩,⟨(R u42 Z2360 42),(R (R Z6805 u64 64) u128 128),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3317,(R (R Z7781 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z599,Z5161,Z599,Z599⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5862 u63 63),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2608,(R Z7092 u47 47),Z2608,Z2608⟩,Z3613⟩,⟨⟨Z899,(R Z5396 u63 63),Z899,Z899⟩,⟨(R u38 Z1939 38),Z6214,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2750 117),Z7301,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4402,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1178 87),Z5555,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2242,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z7641,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4712,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,Z5803,Z1367,Z1367⟩,⟨(R (R Z2452 u79 79) u103 103),Z6908,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3413,(R (R Z7817 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z689 78),Z5178,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5982,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2668,(R (R Z7157 u64 64) u128 128),Z2668,Z2668⟩,Z3708⟩,⟨⟨(R u4 Z976 4),Z5415,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2038,Z6298,Z2038,Z2038⟩,⟨(R u117 Z2783 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4550 u63 63) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),(R Z5571 u63 63),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2278,Z6646,Z2278,Z2278⟩,⟨Z3092,Z7707,Z3092,Z3092⟩⟩,⟨⟨Z436,Z5079,Z436,Z436⟩,⟨Z1450,Z5825,Z1450,Z1450⟩,⟨Z2487,Z6942,Z2487,Z2487⟩,⟨Z3493,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z716 15),(R Z5322 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1817 u103 103),Z6054,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,(R Z7199 u47 47),Z2705,Z2705⟩,Z3739⟩,⟨⟨(R u68 Z1013 68),(R (R Z5462 u91 91) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6350,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2865,(R (R Z7467 u64 64) u128 128),Z2865,Z2865⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4316 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R Z5492 u91 91),Z1088,Z1088⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z6446 u64 64) u128 128),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R (R u57 Z2929 57) u58 58),(R (R Z7528 u47 47) u94 94),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4647 u63 63),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1299,(R Z5729 u103 103),Z1299,Z1299⟩,⟨Z2344,(R (R Z6700 u64 64) u128 128),Z2344,Z2344⟩,⟨(R Z3183 u58 58),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u4 Z564 4),Z5109,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1583 96),(R Z5849 u63 63),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2560,(R (R Z7030 u64 64) u128 128),Z2560,Z2560⟩,Z3581⟩,⟨⟨(R u65 Z845 65),Z5383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z6162,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z7278,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4362 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1160 87),(R Z5533 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2222,(R (R Z6530 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z7592 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4684,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,Z5791,Z1338,Z1338⟩,⟨(R u78 Z2378 78),(R (R Z6845 u47 47) u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3341,(R (R Z7790 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z631 78),Z5165,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7119,Z2634,Z2634⟩,Z3651⟩,⟨⟨Z913,Z5401,Z913,Z913⟩,⟨(R u38 Z1947 38),(R (R Z6229 u64 64) u128 128),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2754 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4414,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1182,Z5559,Z1182,Z1182⟩,⟨Z2248,(R (R Z6597 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u121 Z3028 121),(R (R Z7659 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4719 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1404,Z5811,Z1404,Z1404⟩,⟨Z2467,Z6913,Z2467,Z2467⟩,⟨Z3420,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5186 u63 63),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1773,Z6002,Z1773,Z1773⟩,⟨Z2684,(R Z7167 u47 47),Z2684,Z2684⟩,Z3716⟩,⟨⟨(R u4 Z984 4),(R Z5422 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u38 Z2046 38),Z6314,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2805 u102 102),(R Z7420 u47 47),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3878⟩⟩,⟨⟨⟨Z175,Z4599,Z175,Z175⟩,⟨(R u96 Z1228 96),Z5575,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2290 u106 106),Z6658,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z478 78),Z5085,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1473,Z5830,Z1473,Z1473⟩,⟨Z2495,(R (R Z6970 u64 64) u128 128),Z2495,Z2495⟩,Z3527⟩,⟨⟨Z758,(R (R Z5326 u63 63) u91 91),Z758,Z758⟩,⟨(R u4 Z1827 4),Z6086,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,(R (R Z7226 u64 64) u128 128),Z2710,Z2710⟩,Z3759⟩,⟨⟨(R u53 Z1032 53),(R Z5475 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2095 57),Z6370,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),Z7475,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4188 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4337 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z5496 u91 91),Z1101,Z1101⟩,⟨Z2191,Z6470,Z2191,Z2191⟩,⟨(R u121 Z2933 121),Z7537,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,Z4662,Z281,Z281⟩,⟨(R Z1310 u58 58),(R (R Z5737 u63 63) u103 103),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2348,(R (R Z6710 u64 64) u128 128),Z2348,Z2348⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7760 u47 47) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5139 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),Z5853,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2582 u58 58),Z7048,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3586⟩,⟨⟨Z879,Z5387,Z879,Z879⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6174,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u117 Z2740 117),Z7283,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4380 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1164 87),(R Z5538 u103 103),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2233,(R Z6549 u94 94),Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4691 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,(R Z5795 u63 63),Z1347,Z1347⟩,⟨Z2428,(R (R Z6873 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3355,(R (R Z7796 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z635 78),Z5170,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1700 65),(R Z5871 u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R (R Z7127 u64 64) u128 128),Z2659,Z2659⟩,Z3675⟩,⟨⟨Z917,Z5405,Z917,Z917⟩,⟨Z1984,Z6242,Z1984,Z1984⟩,⟨(R u53 Z2758 53),Z7364,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4420 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5563,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u42 Z2255 42),Z6606,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3052,(R (R Z7681 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z418 65),(R Z4726 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1431 96),(R Z5815 u63 63),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2476 u47 47),Z6924,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3428,(R (R Z7839 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5191 u63 63),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1793,Z6022,Z1793,Z1793⟩,⟨Z2693,Z7179,Z2693,Z2693⟩,Z3722⟩,⟨⟨(R u4 Z990 4),(R Z5428 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2076,Z6330,Z2076,Z2076⟩,⟨(R u53 Z2818 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4608,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z5580 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5093 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1496 u94 94),(R Z5834 u63 63),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2503 u128 128),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3546⟩,⟨⟨(R u78 Z797 78),Z5333,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1834 4),Z6102,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2716,Z2716⟩,Z3763⟩,⟨⟨(R u117 Z1058 117),(R (R Z5480 u63 63) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2126 121),Z6394,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,(R (R Z7485 u64 64) u128 128),Z2897,Z2897⟩,Z4288⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27353 ok27353)
