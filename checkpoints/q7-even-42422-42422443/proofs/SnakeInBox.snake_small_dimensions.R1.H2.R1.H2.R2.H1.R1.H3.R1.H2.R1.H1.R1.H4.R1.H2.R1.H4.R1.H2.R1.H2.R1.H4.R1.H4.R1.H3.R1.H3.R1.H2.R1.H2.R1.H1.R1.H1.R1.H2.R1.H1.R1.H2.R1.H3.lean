import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 1026920777309929518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1026940568519524436) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488242360368) (lf 1153043560464629782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2885804043) (lf 98965107179572) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688749) (lf 8486340042399976734772) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 1022413881966198798) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783927) (lf 8191183127821809025072) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 139647037456468) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 927841586850152502) (lf 135802505339063) (lf 135802505339063)) (node (lf 139652943790286) (lf 124809066627110) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227925) (lf 1153035867104346182) (lf 3227925) (lf 3227925))) (node (node (lf 12819112091) (lf 7527109346167288709164) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969377509408) (lf 1026922977675739194) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1080992018976014504) (lf 1153035863212032012) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211601))) (node (node (node (lf 1204363) (lf 1026915282100977708) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 112155958018094) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 1080983764853276758) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464107210014896) (lf 1153022670414479392) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9887797121270128132100) (lf 918836587625283642) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959857203) (lf 8412643138097551884340) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1022424877485293588) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181802716) (lf 999917876343980080) (lf 17181802716) (lf 17181802716))) (node (node (lf 819738705199775878) (lf 1080989263820882020) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974313) (lf 8855419040162426601526) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876069) (lf 124809066774584) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 127558114541672) (lf 3227941) (lf 3227941))) (node (node (lf 14966841487) (lf 918828890037256236) (lf 14966841487) (lf 14966841487)) (node (lf 125907840311491) (lf 1080976068271833164) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 1153030365788028942) (lf 1941675) (lf 1941675)) (lf 3440987))) (node (node (node (lf 1105927) (lf 126452897726510) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 126450683002926) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 1035947769116541018) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 7231952429390097743908) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 112155823800325) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 8412697181293080428596) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564262040) (lf 1022424877887946778) (lf 14564262040) (lf 14564262040)) (node (lf 1153061708850118846) (lf 1153035866164822072) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14564139161) (lf 819749693805674540) (lf 14564139161) (lf 14564139161)) (node (lf 855786745484361882) (lf 8412634134196832010298) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805324288167) (lf 1022431477910601798) (lf 135805324288167) (lf 135805324288167)) (lf 3359031)) (node (node (lf 12013838499) (lf 1026915279752052780) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 8855473095452583051340) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177933) (lf 6493992585651732906004) (lf 16175177933) (lf 16175177933)) (lf 3539301))) (node (node (node (lf 1646727) (lf 927840488345157684) (lf 1646727) (lf 1646727)) (node (lf 792728653582860428) (lf 6863008549512073887796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297806) (lf 1022405085738827788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852433461) (lf 972881984257245222) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027071633) (lf 113258758045774) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319124) (lf 837769591886659638) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810637) (lf 1044959918857977888) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 1153035866567475262) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 810742496698466348) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 1080966172667183162) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738633) (lf 17181638779) (lf 66527500738633) (lf 66527500738633)) (lf 3260741)) (node (node (lf 8412490009117514285188) (lf 9372026947921477763116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1144027563506188366) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 1153009475603660822) (lf 8523735119) (lf 8523735119)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 1144014369366392878) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1144034160575987796) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 140751985131546) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476770955) (lf 918834388602028086) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 7600977391653600460852) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823360118928) (lf 1022431474152505358) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13872496543863466164280) (lf 8191210149419573297200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801155093) (lf 131950321729622) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1026920777310175286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520355377184) (lf 1022421580829409328) (lf 193520355377184) (lf 193520355377184)) (node (lf 3162391) (lf 8560289158177139441734) (lf 3162391) (lf 3162391))) (node (node (lf 12819112079) (lf 8043618180232095678508) (lf 12819112079) (lf 12819112079)) (node (lf 14161584323) (lf 9371981919621785370682) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 6493974567954688507918) (lf 892971) (lf 892971)) (lf 3375445))) (node (node (node (lf 1597587) (lf 94566926450732) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1144026463994478638) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 1080989262411497558) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818463007429755056) (lf 990906277968871456) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11611021453) (lf 102263641767994) (lf 11611021453) (lf 11611021453)) (node (lf 3959840787) (lf 9371873829932193398836) (lf 3959840787) (lf 3959840787)) (node (lf 12544308434414017740820) (lf 1022401787874983958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 1044956071641022512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410071) (lf 1144039658604183652) (lf 3825410071) (lf 3825410071)) (node (lf 101717040857240) (lf 8855464076158700388406) (lf 101717040857240) (lf 101717040857240)) (node (lf 107598678076771388835266596) (lf 140749837197368) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 140753059381352) (lf 3211559) (lf 3211559))) (node (node (lf 999903581619568782) (lf 8412643133699505373228) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1026930679425286276) (lf 1026932871938097228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 1153035863346249742) (lf 1859787) (lf 1859787)) (lf 3318163))) (node (node (node (lf 581639) (lf 139647037456430) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1080983764853276718) (lf 1417261) (lf 1417261)) (node (lf 122609573945547) (lf 1144034160576233562) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023635) (lf 8560226089090658467876) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 981896877879017548) (lf 3288473613) (lf 3288473613)) (node (lf 3825639461) (lf 9371927873127721943092) (lf 3825639461) (lf 3825639461)) (node (lf 12765696389844703002650) (lf 1022407286104293408) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067249) (lf 140751985377336) (lf 17249067249) (lf 17249067249))) (node (node (lf 1270046982567772170) (lf 94563637510188) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 434221) (lf 9371864826031473524794) (lf 434221) (lf 434221)) (node (lf 9076870068535266394278) (lf 120960238510160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506487)) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 9372026965513663807564) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 7674638249566820237332) (lf 15906676909) (lf 15906676909)) (lf 3457383))) (node (node (node (lf 1646725) (lf 98964972683316) (lf 1646725) (lf 1646725)) (node (lf 1062946280693858444) (lf 819754093999734836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465229) (lf 1022418279878557708) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 8191291208715307974694) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1080977169192976462) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8855274924974350483510) (lf 1499191) (lf 1499191)) (node (lf 8523604059) (lf 1022418281489170468) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 140751985426494) (lf 3326217) (lf 3326217))) (node (node (lf 14832378011) (lf 8855247897879028072492) (lf 14832378011) (lf 14832378011)) (node (lf 17114325175) (lf 1026922976333447226) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404901) (lf 6789122472035066576908) (lf 132506789404901) (lf 132506789404901)) (lf 3227975)) (node (node (lf 1368103) (lf 918833285130780718) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9371927887421373104206) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 972874286601994262) (lf 17114734831) (lf 17114734831)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 98964972404743) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 102260353220654) (lf 3825541157) (lf 3825541157)) (node (lf 59928551661581) (lf 1144039658134208596) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057856689) (lf 1153012774809681952) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624270987) (lf 1026920777309929477) (lf 13624270987) (lf 13624270987)) (node (lf 97318323159184) (lf 8412634130898297126964) (lf 97318323159184) (lf 97318323159184)) (node (lf 5839167571) (lf 140752723230734) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 8191246178216592326704) (lf 1040507) (lf 1040507))) (node (node (lf 12147925139) (lf 1026940570734198874) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 1144014369366638646) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 124809066709040) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 999917878491463760) (lf 3326231) (lf 3326231))) (node (node (lf 12819062935) (lf 9371783753541599313964) (lf 12819062935) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 8043708269816829296716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 8191102044336818536462) (lf 909355) (lf 909355)) (lf 3490133))) (node (node (node (lf 106501) (lf 98965106622510) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 1035941170838618158) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1144040757645852758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 999917875270238240) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 1080966174076698682) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1035926877187506228) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 1022418280549646358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358953199) (lf 7674701319752812838968) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10268893333) (lf 1144040758250029158) (lf 10268893333) (lf 10268893333)) (node (lf 4228341787) (lf 1035927977907241014) (lf 4228341787) (lf 4228341787)) (node (lf 9003074083391570215076) (lf 1044959920871243838) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244331)) (node (node (lf 270353) (lf 94563772039212) (lf 270353) (lf 270353)) (node (lf 56630687948871) (lf 8412697194487219961932) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 140751985033230) (lf 7584194661) (lf 7584194661)) (lf 3473761))) (node (node (node (lf 1630343) (lf 837768490630152199) (lf 1630343) (lf 1630343)) (node (lf 3020201997) (lf 1080989262411497518) (lf 3020201997) (lf 3020201997)) (node (lf 131406606508239) (lf 1080989262948466788) (lf 131406606508239) (lf 131406606508239)) (node (lf 1728691) (lf 7010555472807673069606) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1035940073541779532) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 9371972909123995729972) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253867210) (lf 1022418281220735008) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 8560289150480558047288) (lf 3260675) (lf 3260675))) (node (node (lf 1532059) (lf 1080958476085477420) (lf 1532059) (lf 1532059)) (node (lf 4228341807) (lf 8486430117691059191866) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 140751447810128) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 88255274378863047984037892) (lf 8486529189186280128556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 1035941170838667342) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 972881983049285652) (lf 1957999) (lf 1957999)) (lf 3391851))) (node (node (node (lf 1384601) (lf 1026919677798285319) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 819754096281436212) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965257) (lf 1022431474018287628) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 1044953871946678310) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 9060401236) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 918834385313693750) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909938767) (lf 124809335046180) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 972891881875308612) (lf 3260685) (lf 3260685))) (node (node (lf 14832378005) (lf 7527091331768779194412) (lf 14832378005) (lf 14832378005)) (node (lf 516129) (lf 1144016568389910586) (lf 516129) (lf 516129)) (node (lf 132506789404841) (lf 990888684440387596) (lf 132506789404841) (lf 132506789404841)) (lf 3391821)) (node (node (lf 88858040197222780681601030) (lf 1080962874132037678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521091) (lf 9371981930616901648462) (lf 6107521091) (lf 6107521091)) (node (lf 17114718415) (lf 972881983183503382) (lf 17114718415) (lf 17114718415)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 810742499986800684) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1080966172666970158) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082885) (lf 131949449314388) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419314353) (lf 1153018272367902752) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 131953274978448) (lf 9371864822732938641460) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107586579) (lf 1022408384810631188) (lf 6107586579) (lf 6107586579)) (node (lf 17248919773) (lf 8191291214212866113584) (lf 17248919773) (lf 17248919773))) (node (node (lf 10256632912558071889926) (lf 1080983766396960858) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120639541) (lf 1080963973643943990) (lf 8120639541) (lf 8120639541)) (node (lf 1876195) (lf 1022421581366280248) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 8560289163674697580624) (lf 3277083) (lf 3277083))) (node (node (lf 14966841499) (lf 8043699245025388494892) (lf 14966841499) (lf 14966841499)) (node (lf 55531042086981) (lf 9371873843126332932172) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133264657432618) (lf 1153018271159943182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473751))) (node (node (node (lf 1155205) (lf 112159246352430) (lf 1155205) (lf 1155205)) (node (lf 3154468875) (lf 131948912214062) (lf 3154468875) (lf 3154468875)) (node (lf 44535523139599) (lf 8855464095949909688410) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 6789194542823244169252) (lf 811059) (lf 811059))) (node (node (lf 13892706443) (lf 102262634921991) (lf 13892706443) (lf 13892706443)) (node (lf 12550824099) (lf 981883680853770292) (lf 12550824099) (lf 12550824099)) (node (lf 1777864) (lf 124809066496022) (lf 1777864) (lf 1777864)) (node (lf 141304358887615) (lf 8191246182614638837816) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416393365) (lf 1144046255808168048) (lf 12416393365) (lf 12416393365)) (node (lf 104466155454634) (lf 7600977394952135344186) (lf 104466155454634) (lf 104466155454634)) (node (lf 108203214782563847118798886) (lf 124809335308356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943)) (node (node (lf 2886000675) (lf 1080958476085788716) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 8486529206778466173004) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 972859992816402452) (lf 7315693613) (lf 7315693613)) (lf 3391845))) (node (node (node (lf 79791760605869320014184452) (lf 918833285130780679) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 126451891093550) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439662223) (lf 1144046255204139120) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131093) (lf 7674674288259443916838) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940559) (lf 1144026463994478597) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 1080962874669400116) (lf 134702591025317) (lf 134702591025317)) (node (lf 999919527894007962) (lf 1022431475360464928) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 990900782423916606) (lf 3514795) (lf 3514795))) (node (node (lf 14698373275) (lf 6862999537914772619308) (lf 14698373275) (lf 14698373275)) (node (lf 8523341871) (lf 102260353433658) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 124809469689950) (lf 66528037642343) (lf 66528037642343)) (lf 3522881)) (node (node (lf 125906229436579) (lf 8855473077860397006892) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 981897974504931406) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 999917874464931860) (lf 7584210991) (lf 7584210991)) (lf 3375473))) (node (node (node (lf 1138699) (lf 1080962875541815348) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 837768492375031860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595533) (lf 1044959917515800588) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798679) (lf 7010591507102250238000) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 126452897726548) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 8855355989767643299894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140202699612367) (lf 1022418281623388198) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244303) (lf 140751985475652) (lf 3244303) (lf 3244303))) (node (node (lf 120957017735316) (lf 8412535047308448284716) (lf 120957017735316) (lf 120957017735316)) (node (lf 466993) (lf 981886981401952314) (lf 466993) (lf 466993)) (node (lf 1080992019110461608) (lf 1153022669072302092) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408207)) (node (node (lf 127005875314855) (lf 918834384642424878) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698520779) (lf 119852807929940) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 1153035863883120662) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 1035927981128999046) (lf 1035927976698888238) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504387) (lf 1035947767908483156) (lf 14698504387) (lf 14698504387)) (node (lf 13577312604388730732592) (lf 990879889286758426) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5033385995) (lf 1144013270325116980) (lf 5033385995) (lf 5033385995)) (node (lf 7583703087) (lf 8855274923874838855732) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579089) (lf 1022421578547707918) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781943) (lf 8560118009296671146032) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 119855827861590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9371873831031705026614) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376005665) (lf 1022439172344627238) (lf 6376005665) (lf 6376005665)) (node (lf 3277077) (lf 999917877820375110) (lf 3277077) (lf 3277077))) (node (node (lf 10805764239) (lf 7600896322462261133356) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 120960775716876) (lf 909421) (lf 909421)) (lf 3244369))) (node (node (node (lf 1335435) (lf 1035922481355735084) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 981896874993221678) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 119854821228630) (lf 121510062301325) (lf 121510062301325)) (node (lf 8892402629997261095088) (lf 7674701306558673305632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887797121270329483268) (lf 102260219002885) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3557187619) (lf 8486430114392524308532) (lf 3557187619) (lf 3557187619)) (node (lf 1531287650685304900) (lf 1022431474555158548) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16376496348) (lf 1044953872617766960) (lf 16376496348) (lf 16376496348))) (node (node (lf 1253401) (lf 1080989262411497479) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 981884782378696758) (lf 101717107974297) (lf 101717107974297)) (node (lf 57731139018789) (lf 120958627897400) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 17181671640) (lf 3260709) (lf 3260709))) (node (node (lf 855771900466610318) (lf 9371864818334892130348) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125907840344261) (lf 112158239785036) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958115) (lf 972891878251429902) (lf 1958115) (lf 1958115)) (lf 3473755))) (node (node (node (lf 122887) (lf 131950321729582) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 8053768238) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 9371981937213971415130) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 1153022670682914852) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 112155823800327) (lf 3288473615) (lf 3288473615)) (node (lf 3557187621) (lf 8486484157588052852788) (lf 3557187621) (lf 3557187621)) (node (lf 14564262040) (lf 1022431474957811738) (lf 14564262040) (lf 14564262040)) (node (lf 1153061708849987774) (lf 120960776077368) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1269787) (lf 837764092583591980) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 8486421110491804434490) (lf 483381) (lf 483381)) (node (lf 128108608413863) (lf 124809066889286) (lf 128108608413863) (lf 128108608413863)) (lf 3408183)) (node (node (lf 11476983971) (lf 1080958476085805100) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1035940072535146572) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 7231862348601457147924) (lf 16175177901) (lf 16175177901)) (lf 3359079))) (node (node (node (lf 1187973) (lf 98964972666932) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 7527091336166825705524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125265038) (lf 1022407284762116108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007269) (lf 8191210143922015158310) (lf 2007269) (lf 2007269))) (node (node (lf 14027202705) (lf 113258758062158) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 8043618185729653817398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 140752723378208) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 120960776126526) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 8043591158634331406380) (lf 14698373275) (lf 14698373275)) (node (lf 12819325111) (lf 102262635135034) (lf 12819325111) (lf 12819325111)) (node (lf 66527500738601) (lf 1044959923018727518) (lf 66527500738601) (lf 66527500738601)) (lf 3342661)) (node (node (lf 8412526037914533249156) (lf 1144008871808794668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 8412697195586731589710) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 7674593214670058078230) (lf 8523735087) (lf 8523735087)) (lf 3506545)))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 918836583665713198) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 1035953265466703956) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 6789140497428692369440) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624254603) (lf 927841587856785462) (lf 13624254603) (lf 13624254603)) (node (lf 91882494582086001678942224) (lf 918833285667848244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360086160) (lf 124809066430478) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1693419988264583224) (lf 1153025970023153712) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10182836929063844724740) (lf 131950455947350) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 1035927976699134006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520355377184) (lf 1022424879364341808) (lf 193520355377184) (lf 193520355377184)) (node (lf 3211543) (lf 1153043563685855302) (lf 3211543) (lf 3211543))) (node (node (lf 14966595727) (lf 8412553061706957799468) (lf 14966595727) (lf 14966595727)) (node (lf 13624729795) (lf 1080966173204283450) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 972865489971970062) (lf 909411) (lf 909411)) (lf 3391829))) (node (node (node (lf 1597603) (lf 1144008872278605868) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 113255469662254) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 125352379449430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 8560226086891635212320) (lf 974965) (lf 974965))) (node (node (lf 13758505101) (lf 102263507566650) (lf 13758505101) (lf 13758505101)) (node (lf 12282405043) (lf 98961818550324) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 1022405086409916438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 140752253747248) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214797333) (lf 1144039658738401380) (lf 2214797333) (lf 2214797333)) (node (lf 101717040758936) (lf 1026920778652483638) (lf 101717040758936) (lf 101717040758936)) (node (lf 9003074085041039229124) (lf 1022424880303865918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 1153049062854688862) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619536014) (lf 8855364991469339918380) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1026932878448541828) (lf 1080976068271849548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859755) (lf 120960775733262) (lf 1859755) (lf 1859755)) (lf 3375457))) (node (node (node (lf 1171591) (lf 819754097153851444) (lf 1171591) (lf 1171591)) (node (lf 3288703013) (lf 119854821228590) (lf 3288703013) (lf 3288703013)) (node (lf 114912858300559) (lf 8855473108646722584676) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 1153035864822644772) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 981896878013235276) (lf 5435957261) (lf 5435957261)) (node (lf 3825639445) (lf 8486529193584326639668) (lf 3825639445) (lf 3825639445)) (node (lf 12765696389844702937114) (lf 1022408385615937568) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249059056) (lf 999920075904106552) (lf 17249059056) (lf 17249059056))) (node (node (lf 1270064574753816586) (lf 94563771727916) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 173726729928748) (lf 927843783591706682) (lf 173726729928748) (lf 173726729928748)) (node (lf 8781695141208057757862) (lf 124809335406672) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522871)) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1144026463994839116) (lf 7047028807) (lf 7047028807)) (node (lf 1941709) (lf 972874286467776532) (lf 1941709) (lf 1941709)) (lf 3539303))) (node (node (node (lf 1253521) (lf 981883683739484212) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 8043600170231632674868) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 1022421578413490188) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523817079) (lf 8560226090190170095654) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 1080977169327194190) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930803) (lf 837769594302578742) (lf 34638441930803) (lf 34638441930803)) (node (lf 6376054863) (lf 1022424878559035428) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 999920076306759742) (lf 3178765) (lf 3178765))) (node (node (lf 14832328853) (lf 810742498980167724) (lf 14832328853) (lf 14832328853)) (node (lf 139650796044470) (lf 1035930175722405946) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608659657) (lf 1153009474932572172) (lf 128108608659657) (lf 128108608659657)) (lf 3260743)) (node (node (lf 30239724199971) (lf 98961684070446) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302231115) (lf 8855464089352839921742) (lf 5302231115) (lf 5302231115)) (node (lf 16175194319) (lf 990888685111476246) (lf 16175194319) (lf 16175194319)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566925844524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 981886979388424238) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 1080990361923141716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347153) (lf 6789194540624220913696) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476885643) (lf 1026920779524898870) (lf 11476885643) (lf 11476885643)) (node (lf 131953275011240) (lf 8486421107193269551156) (lf 131953275011240) (lf 131953275011240)) (node (lf 6107603027) (lf 1022399588717477908) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1153030368069730352) (lf 1007707) (lf 1007707))) (node (node (lf 12147957909) (lf 1026940570868416602) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 981884780365398070) (lf 3825655861) (lf 3825655861)) (node (lf 843875) (lf 1022439173015715888) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 1044953874765250640) (lf 3162395) (lf 3162395))) (node (node (lf 14966546583) (lf 7600977387255553949740) (lf 14966546583) (lf 14966546583)) (node (lf 1613893) (lf 8486430127586663841868) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 6789194530728616263694) (lf 811083) (lf 811083)) (lf 3359063))) (node (node (node (lf 172037) (lf 100064618266670) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 113257751363630) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 131949449314390) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 140751985180704) (lf 974931) (lf 974931))) (node (node (lf 9961448974183116652550) (lf 1080966174210916410) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 1080962874132299828) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 1022424877619511318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358953183) (lf 972881985465204792) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805780631) (lf 131950321795184) (lf 10805780631) (lf 10805780631)) (node (lf 3959840795) (lf 9371981917422762115126) (lf 3959840795) (lf 3959840795)) (node (lf 1892455) (lf 1022425980218163268) (lf 1892455) (lf 1892455)) (lf 3522861)) (node (node (lf 1319065) (lf 981879282807242796) (lf 1319065) (lf 1319065)) (node (lf 98530627489893313900199942) (lf 8855419052257054507084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 8560289127390813863950) (lf 7584194637) (lf 7584194637)) (lf 3490145))) (node (node (node (lf 204807) (lf 837768495797583924) (lf 204807) (lf 204807)) (node (lf 90673421184014633310388236) (lf 125352379449390) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609573945487) (lf 9372026978707803340900) (lf 122609573945487) (lf 122609573945487)) (node (lf 1108019663920054450) (lf 7674638259462424887334) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9731956877) (lf 1080976069815566412) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 8855473082258443518004) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920078253867162) (lf 1022421579755667488) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3416479) (lf 1153043562746331192) (lf 3416479) (lf 3416479))) (node (node (lf 1794203) (lf 94566053429292) (lf 1794203) (lf 1794203)) (node (lf 8523341883) (lf 8855364999165921312826) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 14765719651) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 8855464070661142249516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1080977167783460942) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 990896381558767636) (lf 7584211047) (lf 7584211047)) (lf 3457387))) (node (node (node (lf 1646745) (lf 1026919680147488820) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 9371765743541136310324) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965201) (lf 124809066414092) (lf 7583965201) (lf 7583965201)) (node (lf 8523800679) (lf 140751985229862) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 119855827861588) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 8043699250522946633782) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451415) (lf 1022439172210409508) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 120960776175684) (lf 3326221) (lf 3326221))) (node (node (lf 14832377997) (lf 819749695819005996) (lf 14832377997) (lf 14832377997)) (node (lf 4228325425) (lf 8412697184591615311930) (lf 4228325425) (lf 4228325425)) (node (lf 132506789388489) (lf 8560081960708442816524) (lf 132506789388489) (lf 132506789388489)) (lf 3440973)) (node (node (lf 88859811084653856798556166) (lf 98964099989550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521035) (lf 1080977168320561230) (lf 6107521035) (lf 6107521035)) (node (lf 1144046262788341966) (lf 990896381692985366) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 819749699241558060) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 102262634922030) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 1144046255204073556) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789224625) (lf 7010591498306157215776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 100064618807350) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080961228892078224) (lf 927840484922605620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 1022413882368851988) (lf 14698569923) (lf 14698569923)) (node (lf 140753864851676) (lf 8560226095687728234544) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10256777027746147745798) (lf 119855828107354) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639529) (lf 100063611895862) (lf 8120639529) (lf 8120639529)) (node (lf 1892579) (lf 1022424879901212728) (lf 1892579) (lf 1892579)) (node (lf 3359011) (lf 1153043564356943952) (lf 3359011) (lf 3359011))) (node (node (lf 12819030159) (lf 8412634126500250615852) (lf 12819030159) (lf 12819030159)) (node (lf 97926090784102505085681668) (lf 112155958083660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958125) (lf 8191183109130111352846) (lf 1958125) (lf 1958125)) (lf 3490135))) (node (node (node (lf 1220741) (lf 113258757996590) (lf 1220741) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 8053751854) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232238784583) (lf 1026940569861783642) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 7674638258362913259556) (lf 679987) (lf 679987))) (node (node (lf 927820697673220230) (lf 1144016568860000314) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 1080962874132316212) (lf 12550824083) (lf 12550824083)) (node (lf 14564262040) (lf 124809334931478) (lf 14564262040) (lf 14564262040)) (node (lf 141304358756543) (lf 1153030368606601272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14563877013) (lf 139646903238776) (lf 14563877013) (lf 14563877013)) (node (lf 104466155454618) (lf 918836584202731578) (lf 104466155454618) (lf 104466155454618)) (node (lf 108203214782563297027211302) (lf 1022439174357893188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327)) (node (node (lf 87650737709102135901454371) (lf 94566053740588) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 927851487757353094) (lf 8855464088253328293964) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 6051252713483388846100) (lf 7315497005) (lf 7315497005)) (lf 3424613))) (node (node (node (lf 1187975) (lf 918833289090400308) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 131949449314350) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 1022395190134030348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131061) (lf 8191183122324250886182) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456909) (lf 1144026464464650316) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 9372026952319524274228) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832853197) (lf 124809066577952) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 1153030369009254462) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 7527082324569524437036) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 981886979388637242) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500754985) (lf 127558584303720) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)) (node (node (lf 99517413531813) (lf 1035922480349102124) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 1035941170838683726) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 140751985082388) (lf 8523735143) (lf 8523735143)) (lf 3408241))) (node (node (node (lf 1006739467) (lf 1080962875676033076) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 837768492509249588) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858316945) (lf 1022401787338113038) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798647) (lf 7231952435987167510576) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 131950321729620) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 918834387595395126) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070927) (lf 1022424878693253158) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 972891882009526342) (lf 3260687) (lf 3260687))) (node (node (lf 120957017735308) (lf 8855256905078282829868) (lf 120957017735308) (lf 120957017735308)) (node (lf 466977) (lf 9371927876426256826426) (lf 466977) (lf 466977)) (node (lf 8855486620552901755048) (lf 990896381021896716) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975)) (node (node (lf 127005875298467) (lf 100061195714606) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 131948912230484) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 999917874599149590) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539321))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 1080963973643681838) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504331) (lf 1080983764853276756) (lf 14698504331) (lf 14698504331)) (node (lf 132507192074449) (lf 8191291202118238208026) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9597722763) (lf 1144013270459334708) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 837768494790950964) (lf 3288702993) (lf 3288702993)) (node (lf 1080978823360118984) (lf 1022424877082640398) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 139654554501302) (lf 7674701315354766327856) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 1220629) (lf 126452763508822) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 100061330178102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623090256) (lf 1044959919260631078) (lf 23623090256) (lf 23623090256)) (node (lf 3293461) (lf 1044953874094161990) (lf 3293461) (lf 3293461))) (node (node (lf 12819112087) (lf 837764094328520748) (lf 12819112087) (lf 12819112087)) (node (lf 13356277955) (lf 8855473085556978401338) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 999917873928060940) (lf 893027) (lf 893027)) (lf 3260753))) (node (node (node (lf 1597579) (lf 1080958477495304236) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1026932871938015278) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1144034160575987798) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107209818288) (lf 990896382364074016) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11610988683) (lf 102263507550266) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 8855364995867386429492) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 124809066479636) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 140751985311792) (lf 2089087) (lf 2089087))) (node (node (lf 1677910037) (lf 1080989263955099748) (lf 1677910037) (lf 1677910037)) (node (lf 833265998702641304) (lf 9371927874227233570870) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 107598678076773038304280644) (lf 1022439173552586808) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 1044957173837004894) (lf 3309861) (lf 3309861))) (node (node (lf 999887088542466190) (lf 927836087010312236) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 918844288368394372) (lf 1144026463994544204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958091) (lf 8191291195521168441358) (lf 1958091) (lf 1958091)) (lf 3490139))) (node (node (node (lf 188423) (lf 131950455947310) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 139646433148974) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1080983765390327898) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007219) (lf 972881984123027492) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 112159246417996) (lf 5435957263) (lf 5435957263)) (node (lf 3557187605) (lf 8855419039062914973748) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 124809066528794) (lf 1794139) (lf 1794139)) (node (lf 1153061708313116862) (lf 999917876880851000) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 50031738707987) (lf 918828887084220460) (lf 50031738707987) (lf 50031738707987)) (node (lf 483373) (lf 8855355991966666555450) (lf 483373) (lf 483373)) (node (lf 131407143297191) (lf 1022439174492110918) (lf 131407143297191) (lf 131407143297191)) (lf 3424567)) (node (node (lf 12013854883) (lf 94566053756972) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9371981929517390020684) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 1153011674492731412) (lf 1941733) (lf 1941733)) (lf 3408231))) (node (node (node (lf 1253509) (lf 98961684070407) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 7600878312461798129716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092016033906830) (lf 1022408384273760268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007221) (lf 1153025969352065062) (lf 2007221) (lf 2007221))) (node (node (lf 7674638256168252850316) (lf 981897977524863054) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098977826827436180) (lf 8412553067204515938358) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087639) (lf 1022408385884373028) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 999917877283504190) (lf 3260681) (lf 3260681))) (node (node (lf 10805797013) (lf 8412526040109193527340) (lf 10805797013) (lf 10805797013)) (node (lf 140200551866551) (lf 1144016568389894202) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642281) (lf 140753059471464) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 819754091852234798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 8855419053356566134862) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 7010555464011580047382) (lf 7449731119) (lf 7449731119)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 927843783054671918) (lf 3825541159) (lf 3825541159)) (node (lf 59928820162629) (lf 1080989262411497556) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507191877809) (lf 1153011675298037792) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403045515) (lf 100064618512438) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833321) (lf 918833285802065972) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823225868432) (lf 124809334865934) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1693419988264484920) (lf 990899681972748336) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10182981044251920580612) (lf 9060679766) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 1080963973643927606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23622975520) (lf 936845486160740400) (lf 23622975520) (lf 23622975520)) (node (lf 3227927) (lf 1153049061244076102) (lf 3227927) (lf 3227927))) (node (node (lf 14966841505) (lf 8855274919476792344620) (lf 14966841505) (lf 14966841505)) (node (lf 14161600707) (lf 1144016568390189114) (lf 14161600707) (lf 14161600707)) (node (lf 1007727) (lf 990879888481452046) (lf 1007727) (lf 1007727)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1144008872412823596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 981897974504865838) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 1144039658134208598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 1153035864554209312) (lf 958547) (lf 958547))) (node (node (lf 13758734477) (lf 981886982408585274) (lf 13758734477) (lf 13758734477)) (node (lf 12550840499) (lf 981883680853753908) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685190164) (lf 1022408384944848918) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884496544365527102) (lf 1153043562209460272) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825410069) (lf 1080990363466727526) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 9371972910223507357750) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074085041039229092) (lf 124809066823742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260711)) (node (node (lf 1318945) (lf 927836089292013612) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 112158239801420) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 999917874062278670) (lf 1663147) (lf 1663147)) (lf 3408225))) (node (node (node (lf 1237127) (lf 819754097288069172) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1144034160575987758) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 1035953266674679908) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859795) (lf 140751985213476) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1026932871938015237) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 8855464075059188760628) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 1044956072177893432) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 981879282806931500) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8043708259921224646714) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 1022439175163199568) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178809)) (node (node (lf 55528894341157) (lf 981879284820557868) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 113255469711438) (lf 5436416069) (lf 5436416069)) (node (lf 1941677) (lf 990888684977258516) (lf 1941677) (lf 1941677)) (lf 3178857))) (node (node (node (lf 1384593) (lf 981883683873701940) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 8412535051706494795828) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965263) (lf 1022424876948422668) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 1153035864956862502) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 113258758340686) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 9371783759039157452854) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523604055) (lf 1022431475628900388) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 1153043563148984382) (lf 3195149) (lf 3195149))) (node (node (lf 14832328845) (lf 9371756731943835041836) (lf 14832328845) (lf 14832328845)) (node (lf 516153) (lf 1080966172667199546) (lf 516153) (lf 516153)) (node (lf 128108608659625) (lf 6789194529629104635916) (lf 128108608659625) (lf 128108608659625)) (lf 3342663)) (node (node (lf 56628540137507) (lf 98961818288174) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107537483) (lf 9371972923417646891086) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 7674674279463350894614) (lf 17114718439) (lf 17114718439)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 94567060062252) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1026922976333217838) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 126451891093588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347121) (lf 7674638256163890004000) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13624369291) (lf 1026920777309929479) (lf 13624369291) (lf 13624369291)) (node (lf 1080961228892078224) (lf 8855355988668131672116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107619411) (lf 1022405086275698708) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 972891880533131312) (lf 1007675) (lf 1007675))) (node (node (lf 810731505810817156) (lf 1035947770123173978) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 1026920777310191670) (lf 66524279136309) (lf 66524279136309)) (node (lf 811075) (lf 1044959919931719728) (lf 811075) (lf 811075)) (node (lf 3195163) (lf 140751985573968) (lf 3195163) (lf 3195163))) (node (node (lf 12819062927) (lf 918828887621337132) (lf 12819062927) (lf 12819062927)) (node (lf 55531042021443) (lf 8855365009061525962828) (lf 55531042021443) (lf 55531042021443)) (node (lf 811051) (lf 972874286065123342) (lf 811051) (lf 811051)) (lf 3408215))) (node (node (node (lf 303109) (lf 102263507337262) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 5772050478) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898083468) (lf 1144046255204073558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 1153043561135718432) (lf 974899) (lf 974899))) (node (node (lf 9961593089371192508422) (lf 102262634921989) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 98964100251700) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 1022425977131155478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358953151) (lf 990896383974686776) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416393367) (lf 131950456012912) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1080963974181027894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 1022431477776384068) (lf 57731273252903) (lf 57731273252903)) (lf 3359023)) (node (node (lf 1319057) (lf 1026915279752036396) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 981896877006602316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 1153043559927758862) (lf 7584194605) (lf 7584194605)) (lf 3514795))) (node (node (node (lf 204817) (lf 918833285130780677) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 1144039658134208558) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 1144039658134372452) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 972874287675736102) (lf 2007157) (lf 2007157))) (node (node (lf 10805715087) (lf 112158239719429) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 1035926878395613236) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253801626) (lf 1022424878290599968) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3449251) (lf 1153049060304551992) (lf 3449251) (lf 3449251))) (node (node (lf 12550627475) (lf 1144008871808188460) (lf 12550627475) (lf 12550627475)) (node (lf 4228309039) (lf 927843785873408058) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755045) (lf 15235514584) (lf 66527500755045) (lf 66527500755045)) (lf 3244349)) (node (node (lf 99517413499043) (lf 1026915281094344748) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 113257751412814) (lf 14027399367) (lf 14027399367)) (node (lf 8523751535) (lf 1153025968144105492) (lf 8523751535) (lf 8523751535)) (lf 3506539))) (node (node (node (lf 1646761) (lf 1035926877187244039) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 7527109350565335220276) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901283135817486237712) (lf 124809334849548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 1153043561538371622) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 125351037140997) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 1044959919126413348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 999917877686157380) (lf 3162383) (lf 3162383))) (node (node (lf 14832279693) (lf 819749695953223724) (lf 14832279693) (lf 14832279693)) (node (lf 4228325409) (lf 8486484160886587736122) (lf 4228325409) (lf 4228325409)) (node (lf 132506789388457) (lf 1153018271025725452) (lf 132506789388457) (lf 132506789388457)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 1144013269854748718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 9372026966613175435342) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 1153025968278323222) (lf 1974385) (lf 1974385)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 94567060373548) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1144016568389681198) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 139646433427540) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419117745) (lf 7674674284960909033504) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887797105876965343236) (lf 1144014369836744758) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 927840485056823348) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1022418280415428628) (lf 14698569875) (lf 14698569875)) (node (lf 17181868268) (lf 1153035865627951152) (lf 17181868268) (lf 17181868268))) (node (node (lf 12282175639) (lf 1144034161180262490) (lf 12282175639) (lf 12282175639)) (node (lf 8120639513) (lf 1144014369366655030) (lf 8120639513) (lf 8120639513)) (node (lf 1859779) (lf 1022431476971077688) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 1153049061915164752) (lf 3178789) (lf 3178789))) (node (node (lf 14966513807) (lf 8486421102795223040044) (lf 14966513807) (lf 14966513807)) (node (lf 97926681079912863791333380) (lf 981896874993287244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 1153022669206519822) (lf 1941731) (lf 1941731)) (lf 3359067))) (node (node (node (lf 1351813) (lf 9060384814) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 139646433132590) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 9371972930014716657754) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 8560081973902582349860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 1144016568994218042) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 98964100268084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777816) (lf 1044959918186889238) (lf 1777816) (lf 1777816)) (node (lf 140203773386943) (lf 972891881070002232) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416458905) (lf 139647037456504) (lf 12416458905) (lf 12416458905)) (node (lf 104466155389082) (lf 918836584336949306) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407277777095) (lf 1044959921273897028) (lf 131407277777095) (lf 131407277777095)) (lf 3522863)) (node (node (lf 11208532131) (lf 1144008871808499756) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1026932873280389196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 6789122476433113088020) (lf 16175177957) (lf 16175177957)) (lf 3457381))) (node (node (node (lf 1253511) (lf 927840488210939956) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 1144046255204073518) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 1022398488668962828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852564565) (lf 1153022670817132582) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940557) (lf 1144026463994478599) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 1144013269855305780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832853197) (lf 124809335013408) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 972891881472655422) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 7600869300864496861228) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 1026922976333430842) (lf 69823216705591) (lf 69823216705591)) (node (lf 66528037642341) (lf 17181638755) (lf 66528037642341) (lf 66528037642341)) (lf 3195205)) (node (node (lf 125906229502117) (lf 9371981911925203976236) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1080977167783477326) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 972865490508840982) (lf 7449927759) (lf 7449927759)) (lf 3441009))) (node (node (node (lf 1812045835) (lf 98964972961844) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 8043618184630142189620) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1022405085873045518) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986667575) (lf 7674674293757002055728) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 131950455947348) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 9371864823832450269238) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587355) (lf 1022425978204897318) (lf 17114587355) (lf 17114587355)) (node (lf 3178773) (lf 8191291226307494019142) (lf 3178773) (lf 3178773))) (node (node (lf 120956615032972) (lf 819749698234925100) (lf 120956615032972) (lf 120956615032972)) (node (lf 401441) (lf 8486529196882861523002) (lf 401441) (lf 401441)) (node (lf 1049465172316979368) (lf 972891878117212172) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457359)) (node (node (lf 819747502366670982) (lf 100061329932334) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893198019) (lf 8053768276) (lf 13893198019) (lf 13893198019)) (node (lf 111225344864161882050265136) (lf 1044953870872936470) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 100063611633710) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 119854821228628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192074417) (lf 999917874867585050) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403029131) (lf 837769595309211702) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 9371783757939645825076) (lf 7583703085) (lf 7583703085)) (node (lf 941365585509941392) (lf 1022425976594284558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 990896383437815856) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 126452897726550) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 981884780365381686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 23623090208) (lf 1022418282294476848) (lf 23623090208) (lf 23623090208)) (node (lf 3326229) (lf 140751985492038) (lf 3326229) (lf 3326229))) (node (node (lf 14966595735) (lf 837764094462738476) (lf 14966595735) (lf 14966595735)) (node (lf 13624713411) (lf 1035930176930496570) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 140751985016844) (lf 893003) (lf 893003)) (lf 3342673))) (node (node (node (lf 1335443) (lf 1080958477629521964) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 112158239719470) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 1035953265466703958) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464106941382832) (lf 972891879459389472) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13758472331) (lf 102260219002887) (lf 13758472331) (lf 13758472331)) (node (lf 3691405347) (lf 927840487338524724) (lf 3691405347) (lf 3691405347)) (node (lf 1531287650685304852) (lf 1044959918052671508) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884496544902529118) (lf 999920075367235632) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797335) (lf 125353386246244) (lf 2214797335) (lf 2214797335)) (node (lf 101717040857256) (lf 8486529194683838267446) (lf 101717040857256) (lf 101717040857256)) (node (lf 107598678076773038304280612) (lf 1044959920468590648) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 140752388292702) (lf 3162407) (lf 3162407))) (node (node (lf 999903581619568790) (lf 8043708252224643252268) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412634141899923931268) (lf 981896874993303628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 8560226076996030562318) (lf 1958059) (lf 1958059)) (lf 3539291))) (node (node (node (lf 319495) (lf 9060679726) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 1026940568519524398) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858300615) (lf 9372026973210245202010) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023651) (lf 1153025969217847332) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 112159246434380) (lf 2214731789) (lf 2214731789)) (node (lf 29140480991253) (lf 981883682867068980) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844703002698) (lf 1044959918455324698) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1148553160883421374) (lf 1044953873154637880) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 50031738707979) (lf 927836086473179180) (lf 50031738707979) (lf 50031738707979)) (node (lf 3959857197) (lf 918836586618650682) (lf 3959857197) (lf 3959857197)) (node (lf 9076870068535266394310) (lf 124809066971216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473719)) (node (node (lf 12013887651) (lf 1144008871808516140) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 1080976068808933452) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 6789194534027151147028) (lf 15906676941) (lf 15906676941)) (lf 3424615))) (node (node (node (lf 1384581) (lf 98965106884660) (lf 1384581) (lf 1384581)) (node (lf 1062944631225090188) (lf 819754093865517108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1022413881831981068) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 1153030367398641702) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 1035941173053407310) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 8486340043499488362550) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376087631) (lf 1022413883442593828) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 1044953873557291070) (lf 3293449) (lf 3293449))) (node (node (lf 10805797005) (lf 8486313016404165951532) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 981886979388653626) (lf 17114325179) (lf 17114325179)) (node (lf 108807751488355205487591464) (lf 6493974566855176880140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211591)) (node (node (lf 8412526040113757855876) (lf 837768490630152238) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8560262142083443769540) (lf 981897976518230094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194343) (lf 7674638250666331865110) (lf 16175194343) (lf 16175194343)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 102260219002926) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 125352379449428) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856721) (lf 972868789714862112) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 981884783385329718) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833297) (lf 8043699249423435006004) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 1022439170734014478) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267192) (lf 7674737344151785357360) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 99516071190675) (lf 139647037456470) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 100063611879478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1022431476434206768) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 120960776274000) (lf 3277079) (lf 3277079))) (node (node (lf 10403111055) (lf 837764096744439852) (lf 10403111055) (lf 10403111055)) (node (lf 14161633475) (lf 927853679062138956) (lf 14161633475) (lf 14161633475)) (node (lf 909387) (lf 1153009475066789902) (lf 909387) (lf 909387)) (lf 3473749))) (node (node (node (lf 1089541) (lf 98964972404782) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1026933971449659438) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 126451891093590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 120960775880736) (lf 958515) (lf 958515))) (node (node (lf 7527046280383705464964) (lf 1026922978548154426) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 1026919677798547508) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1022413882503069718) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457101795695841518534718) (lf 1153049059767681072) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825475609) (lf 126452897874022) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 8855473083357955145782) (lf 1531963) (lf 1531963)) (node (lf 8707908163813707907236) (lf 1022439173955239998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309863)) (node (node (lf 270361) (lf 9371873825534146887724) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1144026463994560588) (lf 1630279) (lf 1630279)) (node (lf 1071986468854513834) (lf 1044953870336065550) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3440993))) (node (node (node (lf 1368199) (lf 837768495663366196) (lf 1368199) (lf 1368199)) (node (lf 3288702989) (lf 1035953265466703918) (lf 3288702989) (lf 3288702989)) (node (lf 114912858267791) (lf 9371981942711529554020) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 140752253648932) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1026932871938015239) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 1026919679140855860) (lf 3557072917) (lf 3557072917)) (node (lf 121510733373595) (lf 828750299010629664) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 140752253812792) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 1026915279751725100) (lf 1269899) (lf 1269899)) (node (lf 4228341815) (lf 8412643141396086767674) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 1044959922079203408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 9371927868729675431980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 981897974504915022) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 1153022669609173012) (lf 15906480301) (lf 15906480301)) (lf 3359083))) (node (node (node (lf 1646737) (lf 1026919680013271092) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 8855256909476329340980) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965261) (lf 1022425976460066828) (lf 7583965261) (lf 7583965261)) (node (lf 8121147479) (lf 999917875672891430) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1144027564110495822) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 918834385179476022) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523604047) (lf 124809066610724) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 1153049060707205182) (lf 3244301) (lf 3244301))) (node (node (lf 10805747853) (lf 6863008545114027376684) (lf 10805747853) (lf 10805747853)) (node (lf 516145) (lf 102262635151418) (lf 516145) (lf 516145)) (node (lf 132506789404873) (lf 972874285930905612) (lf 132506789404873) (lf 132506789404873)) (lf 3375437)) (node (node (lf 56628540203047) (lf 981883680853491758) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 1035941172046774350) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 7674701301061115166742) (lf 16040911055) (lf 16040911055)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 810742499852582956) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 1035930175722176558) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 1144040757645852756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419314385) (lf 972874287273082912) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 1035927978913873974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275011216) (lf 918833288083767348) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107586627) (lf 1022407285298987028) (lf 6107586627) (lf 6107586627)) (node (lf 17248985309) (lf 990906279042613296) (lf 17248985309) (lf 17248985309))) (node (node (lf 1237015) (lf 1080983766262743130) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 1035927976699150390) (lf 8120639543) (lf 8120639543)) (node (lf 811043) (lf 1044931878828441648) (lf 811043) (lf 811043)) (node (lf 3244315) (lf 999920077514719312) (lf 3244315) (lf 3244315))) (node (node (lf 14966546575) (lf 918828887755554860) (lf 14966546575) (lf 14966546575)) (node (lf 55531042054213) (lf 927853681478058060) (lf 55531042054213) (lf 55531042054213)) (node (lf 614443) (lf 8191147080333092323342) (lf 614443) (lf 614443)) (lf 3424599))) (node (node (node (lf 565253) (lf 102263641554990) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 119852807913518) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 139646433427542) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1153049058693939232) (lf 811091) (lf 811091))) (node (node (lf 13892722831) (lf 102263507845178) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 1144013269855010868) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 1022431474689376278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358887647) (lf 1153025970560024632) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14563877015) (lf 1144046255673950320) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 1144014369366933558) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214782563847118798918) (lf 124809066872900) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408175)) (node (node (lf 2617548835) (lf 1035922479140995116) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 9371927886321861476428) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 1153049057485979662) (lf 7315693645) (lf 7315693645)) (lf 3375461))) (node (node (node (lf 598033) (lf 918833288956182580) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 1080990361923141678) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 1144040757646000230) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 8191147093527231856678) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 112159246712908) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 9371981916323250487348) (lf 101716973625493) (lf 101716973625493)) (node (lf 990912328639266970) (lf 1022425977802244128) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3482023) (lf 1153029269497610302) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 6715425585324827770924) (lf 12550627467) (lf 12550627467)) (node (lf 8523341879) (lf 9371873833230728282170) (lf 8523341879) (lf 8523341879)) (node (lf 57731273498665) (lf 122060287008862) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 1144027563506171982) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 8191291198819703324692) (lf 7584211023) (lf 7584211023)) (lf 3285391))) (node (node (node (lf 7379454317793767374980) (lf 1035926879402246196) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957880799342247591950) (lf 7600896326860307644468) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858317001) (lf 1022439170599796748) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800631) (lf 1153049059096592422) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 125353386082388) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 8486421108292781178934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418639) (lf 1022413883576811558) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 1044953873959944260) (lf 3211535) (lf 3211535))) (node (node (lf 87971266199692) (lf 8043600165833586163756) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228259873) (lf 8855419042361449857082) (lf 4228259873) (lf 4228259873)) (node (lf 1080992019110461640) (lf 7231952416195958210572) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490125)) (node (node (lf 88859811120685952352403462) (lf 837769590141796398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 1144027563506466894) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 1153030366324899862) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 1026915281966759980) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 112155823800366) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 1026940568519524438) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818464107210014928) (lf 972878685319659552) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 81000834017446539126980612) (lf 1144014369970962486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 8043708256622689763380) (lf 3691421747) (lf 3691421747)) (node (lf 119860928987282) (lf 1022421578950361108) (lf 119860928987282) (lf 119860928987282)) (node (lf 17181868252) (lf 120960776011824) (lf 17181868252) (lf 17181868252))) (node (node (lf 12282159251) (lf 1035953267681312868) (lf 12282159251) (lf 12282159251)) (node (lf 94300641405253634983526424) (lf 8412697182392592056374) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1859747) (lf 118759604641848) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 122060556402782) (lf 3195173) (lf 3195173))) (node (node (lf 14966841495) (lf 8855355984270085161004) (lf 14966841495) (lf 14966841495)) (node (lf 125907571876035) (lf 1026932871938080844) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941707) (lf 990896381156114446) (lf 1941707) (lf 1941707)) (lf 3391835))) (node (node (node (lf 1613957) (lf 119855827861550) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 119852807929902) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 8855473103149164445786) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 1153018272636338212) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 927853682484691020) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1144013269855027252) (lf 1482805) (lf 1482805)) (node (lf 14564262040) (lf 1022418280818081818) (lf 14564262040) (lf 14564262040)) (node (lf 1153061708850118878) (lf 8191291218610912624696) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14563942553) (lf 810742494416715820) (lf 14563942553) (lf 14563942553)) (node (lf 102816283967642) (lf 8043699252721969889338) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407277777063) (lf 140752723673156) (lf 131407277777063) (lf 131407277777063)) (lf 3309873)) (node (node (lf 11476967587) (lf 981879282807259180) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 9371972922318135263308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974509) (lf 972865490374623252) (lf 1974509) (lf 1974509)) (lf 3506533))) (node (node (node (lf 1384583) (lf 927840484519739399) (lf 1384583) (lf 1384583)) (node (lf 130304007577741) (lf 139646433427502) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781587041621250719886) (lf 1022399588180606988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564533) (lf 7674701309857208188966) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 1144026464598868044) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319140) (lf 7527109351664846848054) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810651) (lf 1022439171941974048) (lf 1810651) (lf 1810651)) (node (lf 3178761) (lf 8560226103384309628990) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 810742496564248620) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 1035930175722389562) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454227529) (lf 17181728984) (lf 62129454227529) (lf 62129454227529)) (lf 3227973)) (node (node (lf 6641602578041397330052) (lf 1080958476622889004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 113257751429198) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 990879889018322966) (lf 7449927727) (lf 7449927727)) (lf 3457393))) (node (node (node (lf 1812062219) (lf 98964099989511) (lf 1812062219) (lf 1812062219)) (node (lf 3288719405) (lf 8412553066105004310580) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595473) (lf 1022408384407977998) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114783975) (lf 972878686393401392) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 9060679764) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8412643139197063512118) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587343) (lf 1022431475763118118) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157))) (node (node (lf 10805797007) (lf 9371765739143089799212) (lf 10805797007) (lf 10805797007)) (node (lf 3825606689) (lf 8855464078357723643962) (lf 3825606689) (lf 3825606689)) (node (lf 1080992019110232232) (lf 8191291194421656813580) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178833)) (node (node (lf 1035920284480454790) (lf 981884780365135918) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698537163) (lf 139646433149012) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510795824) (lf 140751985098774) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4440087369f93170c7c581fe9f8f146c28f81fe8f4b1b643d24fc590021e7a7e0c4050807100c0164fbd87f60fdc01644cf87d21a440a184cf158e13d42658fbb8d4e1226244879e9f7302541c7810100593ece2e682629a2f0a1c2fd45898b1220223e2c51d0a3e00b227bc67509ee1a9a3bac7e10ee91d3e79c87d88e7b1cd436dc8050fb117f62ea85d18d221aa229dc2870bfd12de28c86630b8a14b221cc5190b923e120fec6db0e79008e2cd85a7004612dc01181fd08722b74339867715aa07e4538443983fa17b47e08ad483fb008c10d82211f662b3c2dc8511043a17440f4853b15ba17c42f485ed154e2b644f98ad504620a040fe8d170a721f0c3e287c70dba1b4c36a87d90fa21ce42fe8599087209da29dc74f1f722b6434885d11f521aa440586d70e7614ec4f94fa986b227ca3a7c5d103d227cc3488fa88d7b0de417b45898fea1f1a29dc0230ba2169c2cd81e904d612de7c5896a888b08dc13a426b84620a0413a4023804627ca0fec5510aa63ecc5674023888a2b1c34981fd038a06f42e885a703d209ac56e85f10bda2a9c56a83ef00461af429d84b7046e0ce454244b78a2612dc194c3290b3114ee2f48ad90bda16c456786631f7512de28987c5157a19e413dc3b10a75008e0fe8023038a1114563826b15ba17c444085ed0406162456a85d103d21a042898aa711020da413d8117157a19e41d884950a7612dc3e487e10f3109ee184832d00d604f413d458989ce2a9a13dc0bb035509ae2228ac70d2607f40f4874f04d6138c27a8aa70bde17ac56a8ad905060d6428985d10b4a1aa4401880910161b7436a86d70fb21f1c39d853b04ea09ec1d785890162117423385fe84d707f43a781bd03d209ac55385eb15b217442d3859b1f7a0d64353880b0dae1cec13a823112d6098c1338fbf81b60a627dec5a70b3609f41408fbe8e9f19cc33b8ad503f629c2135c445158e1a4c0fe81c5037a17440f4888104d62b642f38ad5040619cc3a7896b1f5308c41ac8fa89f6f16643d187e10fa53ea6357880b0dae1cec13f82748e9f179c56a86730d2617442d3859b04c609f41ac86af10161b5c39d8275046e2a142f9c363067109ae21b86a5088a2b1c34981fd037a17440f485f50be607ec53883610cee1abc401880b0dba1b5c3ec873b0efa3ea4118896b04d611ac54b85a70b3614fe056826684d71744135444583fa07140de81e91f6e2b5429f85e70bde17b40fd89f315b22a9c56e8a711f7a1d3c2e88aa715ba19dc34884e30d5e202c36b873b0efa200c36e87d908da3ea4135c5890b2e17fc13584448e9f13bc53886770d223ef42e885a70b46166c35788070da61d3c3f38fc5091e190c2968ab5159e1974288863d054a2a140b1833e9f8b29c42d284d902863f0c0b18a849f8708dc15283349f6f3edc7e0c67915793eee2d1859b1f753efe131896a9f6f144c0fe81c5037a17440f48fb70a7215447d98acf0aa63efc56c4fb38b46166c7d94fbf8a2607a42e881fd037a07147db853b0bd62a9c1d88abc9f7b169c7de4fb78ba2169c3e187c70dba1b544048ab51f6e2b642f489f315ba1a447dc86af1f7b0d341af8a8502c60d027dcc5eb154e17a42778adc8d4f1a443534fb78bea14cc2d1859b1f723edc5678fbb8a5a3d242984fb78fb21edc28985d10b4a166c32e8fb69f731f643db85130ba216942cd86550cc62b3c7dbc5530b6214941c98399152e136c21584670bf13ed62498ab49f67198c2964fa19f421e727d7c8031f4320143b741fd910207f40ff85ef0bda2a9c56e8fa109ee2af27d0c5ed15ba17bc55385e715b227cc0f48fa10b4e3ebc1af8a851f630acc7d34faf8ba21a4414186ad1006202c36e86d70fb21cec13a85891f5b11b42ff4fa18d2217440f4834d1f420d341b18a851f5708dc7d4c28304e93e9e0a883409f4b1f8439d4fa38e761f844054fa18e761b5c40586ac9f3f03c408a4f9d809e07f27cdc7d70dc93e661c283bc85cf00f410d81bd03c50b7616e864505cd3e5e027821d03f903de180832a81eb03dc07a86529f2b0ab419c4f93807604e403b45458a3615142d74f91837a07827c7c05107160fd41dd4f8d809e08f40ff4f8b843a086c1314f898386091a7c3c3d307aa10aa7c2c23f0b5d3e0e2f783f50b5d3e06027821f00ed3dfe30b848c9efb01441ec80769ef738dc2fb8e2c9ef3146c33f86529eef05941724f7587c6185c2bf471f8ffe1c7a7b9c04f043a080a3b2c7fd0ec93dc62e286630d393dbe03584ba8fab1ddc2cc86d90fa93db624884b09ed705740b0802c9ed31a441528677066a3d3c3544f679ea214127b2c8050f5512263698806890b121403784889ec7194426c4f6184860914799cf3309b13d7e15682e49ebb1b2c350452b8a3214aa7adc33b067a19147acc5a10d453d5e38687ed0df13d562e583f90d463d4e32184d68eb31b6c3ac4f519e721eaa7a7c8071e9b20043a74f4b88d214127a4c3df0afd3d1e11f833c9e8b1a4435588070da61e7c1f685bb1e8a18dc2634f458d22178c11886a91e871664403832990021f42193c32900e20c9a7a0c66f1e7f196c18c868a9e7b1a4c79dc493098d3ce640288029e6f135c328833e9e6b135c799c49b093a00b2798c38b07853cbe34086c69e5b13ac1f583b1088515e60358071053515de2bb80750af1) (q (ReplayFast.packedGroup 6 0x3e427bac22d1ee907fe02781fe8403013c1004205809e08121dfc051077d0f0e02883c2877b01441de43bb80a20eea1e0c05107813cc60288f308407013c10141e1807a07827aac4db1ea9072628f81c8872314741c840bb809602ea2a7c51b0a9d04860268120815f00e4057411580760452296c5190a59153628d854c8a97146c2a545498a3615222a3c51b0a8d077e01e81de83cf00f40f341e3807a078a0f2c03d03c90e9e01f83a6874b00fc1d243ab807e0eaa1d4c03f07510eb601f83ac8a5f146429745318a3214c281bc03d206d3f1e0278fc6812302442d750498ab20c5c76a5047877e14741c68652a08b194c08190438b5616a404b87c480430e3c2038021093d41062248486a07f176c29c500b804a1004805503d880202e404b503b8bd640e61fa8460a06f017c00e81e2a06b0134027830ea0673ce43db50318a26177c33d81ef0a7140be1f78f3ca05b0c4416e502b8e260522814c1e904fa09d2813c3652031409624a84f309911df63f0877ca04713cc35350219fce407a80ac27f2029407e14f831305ed1fa63fa848f0fd11cd64028734a03b0824682501180b24044051501b80c6019c14850198bd21b0280bc5e70a91405611882748f3b1e7440287ab0a091f1e7d084128ef71f1c3fa877a8f7b1f843de46e38fda1b8c02c4ff99ff201627fdc0591ff6073a809c13500ed1c263fe8708a00b04f480247e790021f9c31e46e58dca016237fc7ff0dfd404637686e097c3139427384e917c1403e8068c2509d62fa2806c4ed09de2f62805c3bf08c91d163fa8744a013197c803c7f50fd31fa431e46f58ffa1bd2376c7ff0dd9401606f8076a007038403b5001808a1c2c08d4fff89d2307a489c39309452446489891100ed3ff602c81d11ff71c7c37046e58dca04343eb87029ff31b8c3f687829fef0a3c03b4ff584520a42390c7ed0e413fce494892b00ed3fc606c80769fdf050403b4fed8be20ffc363864909a13fae0a88f469fd30aec15c8fbc9f4f19fc2f686c09ecb1a541ae84bc8f9f3d943ce47979f4e1b0236dc7f50f2d16662cc85f90db61f3a3a9c75b0ea53f9e3a387c98fc21f227f2c4b91e4d3f7e13f82789fbb125427284c68047008c54285cd068a25aa36bc0e3091a1b4e03a829a804716842cf8fdd158e1b4c56e80231fbe172c54b86d70d763f8e0a8833c9fbf1b4c56e80231fc61aec35b8fde9fc71a8427086d7152d3f8634e864506713f7e2d7864f06713f763698add09fa008a13dc51304f53f0633985db0d4d3ed62d4864d09ad3e6e1d885368da71b4c4f94f638af23bb6114832c900711e422f46dd87ea10aa369c3590bc61a440118f63110221f47768a710cee1abc40186dd0f561b4c56384fb02c62a9c3cf84db1e962a5a3cfcf35067e3cdc15c82bb1f811b4e7da86d28dab16fc36546d39ec60d642f186911dda29c433b86af100e1b4c3cf88090daa1e5c40186dd0f561a9426484c707d20fbc1f68aa7152e008c55e8f9b0342172c7b185050962119c1d7845f09c217ac7ae4f9b828613847ad47138ffa1c4a79dcf9b00b13cd62d68243048a3cd2776c3590bc61a447b18fd90286058c5638abd092a19d426484890d5d3b4e24a84b29ceb175435347d38fa61662731c5e90d7d100e32882b90576100c26c4e5b94e2395e0a88fd89c03173c3d94d03847e1ece05682648db320143ce46ad8d221ab236bc3ed0d263d8c7b88acf0a2216dc55a8f3b073219743ce86dd0ede1edc209852508ce11bc234855115b22a9c2df85eb0c3d133e2f486c4897b19dc355415b8db21eca011c023097a16b42d2859f110221f419e85f30672056c53886450c960ae4351873b1fa62b7455386770bc2133a25ec0231ec60d341b38add0d220d8c53886770d56200c36e87ab0b5a12f40a8833e897b3d8c440887d05720aec7de8fd3152e3d2c5534023897a054419e84bd02a2008c70086d71ec622041b18a710d9627cc2df85af0a36147c56a820503de340a700cf631cae0d8c53883271da60cfc15c837906f63ab471a8f97030a39d41798e009caf1b5c56e8f631cb5008e36b8add1ec6395c0118e5b86820acc53883571dd9008e0118f6306c629c41938ed31cea0bcc700818506f638d272bc0230dae3d8c731836314e21b2c19389f30bce182c56a81ef1cae0de472d4e6380462b747b18341056629c436585e713e62b541b081ef1cc51b5e7b183670682192c159873b14e2008c2f689f30dae2b522f9c2b30be512f60a884bd15793f6e27084309fb30acc1b1833a897b3f6425e46d783de0d5473144bd93e6169c7b184b9097a2b741b38f2f1dca0d5453844bd9ec62b1c24a89f3047e25ac11786930dad12e625c807309791cee1b386c68daf19d42f1835904fe1ab4401880910161b7436a86d70f561e5c39d8507096609e40d68117016206927ecc88110fa058c26c86511ec20cfa7e7c0b705213d8e7b18297958e139455e4293852e01b41494f639ec6091412185ad09c6220443e81631e653d8e7b18fcf15ba138c1b386c71f4f192c7d34f63957a3f3c56e84e30b4a17c455384f1158e058c1b38f6306813f5e05884609fab1e7436e87d90bfd1aa62f186910cee0d843544fd388020ff40164fd18d2219cc2ed86a89f9f13b455e4fcd8d921b027e5c221043614b23e8c6dd0f9e166239bc59904ea) (ReplayFast.packedGroup 6 0xfd435d8229227e03dc8a6c06b226544961fa85c108f217ac11681a108be0f64892847907ea17ac0d0845f07b21704893c3b90ad21384893514b80fe02d2891c70d0231370e0198037006a370a7c3c3f508f217ac28d85191f0e08b42be83d908be068422d4f878a3611e42e083f50bd6188c1148f872242068422d87fd22453e1e2f584790b82146c1fa845f223e13847c3514982720b928a3cd431a0214d46ad5125a24a15f28a2c49509223022895c2292255450e17f8135065545068a08add0cc230728a0c6590cb62ada342c3f5064e199c342512587ea1aec331913f064e1a163fe86850a620b44892513f860244fa07bc32b01ee44fe17d9124a27b1ff4217513b846e09e289cc22907ea1aec23091210ffa10bc12b85af223e0da489bc07306551ff61e987fca26b1db4404513386d63e141485131836e073a897c0b500fe32a2896c25b03c144ae12b9120a2531a5c3319127875210aa892c051208e1ff434b842aa24702b42174fff9ffe30b2890c0d70521447e28e83bea23b0bf4860511b9dd23b241b98ea4a2331ab47a88508a22f08fc87d91158c8a0cfa889c491094d4446085910f8dfe1c2a886c665055a1a74885c5a1067d442615983650675441e2db90ec8de31bc4381510580d60a62881c38d093d440633586aaa1ff18cc2c784c6a1fb2d4c2348b44a1f7173434e50f98566194a87bc6651ebd43d60e58526a1e7073432f8526a17f199434e4797a17e1e5c34e50f18cce194a85ec36505661a0485e50ef89261322876c3990a5143ae0ee82e4a1d32a542348aa4a1cf0c5c34550e58912132a871cfd30b5d417e333905ea1c3199c29550df8b26131a86ec0850059436e33e8671186543660ee852ca1af07bc13a50d58b1240c27f3c1ef20623f9c17b50d3855a0cea400c5e5100143463b6868aa19f1b8c37c50cd80ea432e03884c2a19307bc73250c7892212ca862c5ad04c9430e24a849317f5430610f82028f2f166c2d08796a17f18fc32290bd8d82169c19c4ea784fe3a9a85dc13d065542e6035848ca16f0ab417050b58dfe1b7a859c1dd0b9214c2858c1590f3d42be1fc908ea15b173435150ab82b23d6a854c3110d15429e24884a2a14b19d4851c6ab1ea2141a850c23f0671427e1fc84dd09ad4276156865285831d8c3b69007094e0b04345509b87a208647fccff908e9426627086a2a12f08fc7ca509583aa098a849c3890749424633f85ed0d7d423e2e780ad0861423679c84c70b1e1a9a845c3af096142262a89087875e151a842c7a50991420e19383191d9142062db865d09220e6425184130eea1e3a83fc5ed0cfe0f5c1f28546a0fb17b433f854f0a8e08842c0507b84423e7283ccfc5098d41de2e286630d351f863f090758d0e41ce3c987ee8747171c1d1852aa0e31f9c403506f86220b7a836c7a50c7941662e29058a0c30e64830506b8282130a834c22d0af5419e11f833ea0cb08b42bf47278dc21c9c0f850638aaa3da62db8f68a0c33f243f9505f83ba0b7a82ec8071f8a1fca82dc3990922197425150598cc614aa82bc59f0d3541561f687b88f9f1f3c28350538a4a4146251904f8f221efa3ebc4690fad41363be87a2a08313842e586a0a07f056c28250258b96138434d501187da131a805c22303cd4016115857a9fbb0fbc2634fc989463f0e3b187a09f3719643434f698732149279ec23706693cb6115857e900b17c435f480184621e3222ec5a508b91ffe73985351e0d1ff61c283be8feb155434347f387da3cf23f6c03120211fae00c900a8fcb013c7e447e18cf23e6a3efc35d1ed11f5e2ee8f2c8837106c82047d38a2640fa3e1c22920091eee34890248f731a4c7ee426b8bb209aa29fc5cf0a7d1ed61ad8fc2897b1a4425e45258a221492085c033021514de289853683a300d40e841d3806a074a0e7c035039d0e7601b839c873700dc1cd409f8062027a050c0310141026e018809a813b00c404e40a38062028a08dc0450235046602281188167010c05940b5808602d20f9c04703e507d602381f483e3011c0f841f7808e07da086c03302190ed602483b4876701241d946ab8d221aaa29cc5130a711dc640087708f1720043c547a990021ee2373c8050dcd06ee40281ba8f2720143e14785900a1e4a3a0c8050e81004e3eb80128ec31f5c3b0472d8fae1cb2391c7d70e451bc63eb86f08df71f5c37d476b8fae1e123b4c7d70ed51b3e3f686ce8ebf1fb43af472b8fda1caa386c7ed0e191c063f687008eb71fb43b4474b8eb61d2a399c75b0e651e6e3da879a8f231ed43c847778f6a1dda3c6c7e10fa51e1e3f087de8edb1fd43f947638fea1e323aec7f50f751d5e3ab87628e7f1d5c3c347318eae1db2397c7a90e7d1c9e3d4872e8e4b1ea439246cd8ffe1b3238dc7ff0eb91c563ff87148dd31ff4393463d8fd618f2373c7e50c7908ee398823a83771c6c0dd40598dd20162370c6e700b11b7e37080588da31b7c02c40138da2004a367c6cf00251b363668012882f0e642db865d082e026413381cb0a510cd634a83348d5f1a4435744cb8d26132a263c693098d132634984c8899b1a4c26645278a22149a294c5110a51405e28d9016a07711e481d4d038b9e340a7f6c4f91fd9412e10d8f9c9f9714647e54f9f80763e7a7ccc0511f313ece11f8fb289ef178427b4f918436))) (q (q (ReplayFast.packedGroup 6 0xa2a050c35906a20d54576409f8142027c71a813706fa3ab209bc13700ea01bc2fa8298826f027c84885f503a23c9c09b84c11e5601c40358bda83a3027c2fa81d11d5a038c14c807109823c9a0e8c0a1013e0df471a4137a19615fa04fc09f050628cc3ff81d1014242442fa8e33098201c40a08137040615fc7108de11c2238dc1798a070ab2280a519c68106d21b0a3ffc37d013d074604f80a103a21ffc2818a2b89723c523ffcf7b07ca38ca0e8c1d107c201d4039809f050602843ff8681065638cc1bf8ec88fff0f8c1f09091100a28c47048a32897701d489b41d187c601d4039809f0506424427584bb0d860da40e844bb80ea01cc34081d18656290204fc5f5013e11b470c809f086e42442fa83c103a2122c07180d91d2611046cc41d1813e11b421b80a10bea38b474e8f01036211046d480d701760a641498a2b00f2081c1158223043a08a41248d8101363c747258e6d1d821ffc377409f8bea027c204846f1c32074474e8f151c1a12ea0e8cd8f03a13866037807505323a741f08ea49b1f038c24641d19d3a12347b78ea4813f02842fa809f03a2140c515ca2b1b1e01bc03a83e105323a726c7c4bb00e201ac14c8eab1d3a35ae211848c94573a9478a8d5f1455074670c80db03a128ae06d8293053245a412b80750be20c34246409f814217d404f80bd036238640e8c29900ea01c42608e32813f02842fa875703a228ac6b5809f1b1d383603891049b3b046400681f0813f01ec05a86f70dda027c1248292945707442fa850306f628ac1148d9d22ba2e4c6c04d9d845236a45c9c0e3053128ae6ce915d1af1074605085f501ae0a6411481d11af20dec6b541d181ae17d414c8229043a088c11582070526092405080a30dde074471b8e0d1c2238843ffc7210e5606dc8b641d181ae17d414c807100ea06bc28181d122d2157e25d8f1483a300c406b90910bea20143408f7305260a64124807500e2081c11582230146130472686ef1ce63ca40db8721008e07442af86e28eaf12e475246bf84520a62050c4b9014242442fa86bf00de01b406f857f1d4a3ca42fb8f148d7f12e43ab80a1212217d485786bf227a28ac14c8f2d043a3ca478a846d08de1ffc5c946bfa1220f041df85f107161afa857c0a10bea01d414c8a2b0be22014362863f031211842cf869c9457028425c8ea5050642bc791816902e628b451584d90b3e16b4132911aa27b17c48b88462a15f02842fa8f270f6601bc03a83e51e562f6e14c8eac8eaf02843ab90af050612e47938ea501be17d414c821d045601d42e7909122e6169c12b86c5227a0f04794818517b63c528b9cea501be0a64111853ea15f1d5c2e780a1212212e485780ad1e4e44f45164bdb88da3c1c6ff87ff095e2f6a89ec5f107ea44f422d50af8142412626e90ae94574244324849b0d860f0c0c28f271e2a11b451590491e0d40e62f890388eaf12e43ab517183121b12704c5591e511d5e05085f50eae382288dc0a10bea38261498ea505060a1c78a846d128d1d5e05085f107ea1afe362818908c1028684886bf0be2201436286490d0203842fa875705060a241438e0907c60282704c0e10bea446c050c48d0f663c9c2048437030206248ac8e091b6245c403f914b015a1bdc6c386ed0141446e039807507aa0f841958f071e4e06145209049895e37fa520c9fd14824124521475781c2446c3ab848ca23701d41f082991d491d5e070840908ee0fd43d9875705260a647b98f2d049202b410382290312061423287fd1ce63ca46ff8db11b0e3b2477c8047079e02fc09487ec8eaf1ecc75247078eae1c1a3d9c13f09811afe07085f522de122c03983e10d7e1b0c340832b22d2446a35fc0e10bea122c1f08485030245a475282830f661afc324909f1e4e28b68b984e509d628b28b9ca3f09ce28aa3d9c5f5090a038424583db22d21ecc2d283e122e6108c26a8f2722e20a1c75551738f6616942cd843309ba3c9c8b882871d4945c64a584e512991ece2d3859b0f653cae78d85f71e5545be03a806d091545b60e881cf0aa60c4c0fa516b87961b8a8b4c0e30916459e03a8298a2cb167c2d68262884b173420ec6650d450c3620e84250b5d0c16186864b06093a9e0698ea681ff03fc32951638216002404d5161811e02ea382c7250e09457603d915ca2bf1bb437b510f8216443c08d515d816a457437b471781de052c08d870d0e2d4576376809ca2b7193c323830aa2b30ffc27d84d8a2af08fc83382ad0572099413391558446078a8a9c2e5224f08940f05125824e452c0778f878df21c3408d4ea7810a02ba19bc4e91d4d03de2f5847907ea03dc23085c11f0e16bc22d91250c4608b41ec91270afa0cdc04787fd077e10bc01580ad048d4546251878b0fe11a163b68688866f01441b18337064e1a1433386b5208d449e2f5847907ea03dc2e0845b224a188c1ec9126a29f1e6c3fc514d86862e0a89fc65d0cbe195c55a51398cde1394258513389ca3a82895c6e70fdd44962f5847907ea03dc230845b1f0e170430c822901ae44842d7912b047a10bc89291331f2e1ad42a49138a24b17ac23c83f508b644fc3fe40f7834211e42f583f508be11e42f585c1224a188c11486bb1f0e0fd407b913f229a0caa89fc30105fa405a07bc22907ea16bc07b806f07a60a4412b842e81ef) (ReplayFast.packedGroup 6 0xdec6348cbf018e01f40ff809b19f21bbc023820f001f06bc3714005857e146c28c8ca9035a14741d5864f0c8209240bb91bd05c2003c2b1800518da0f3c1b88c6b223a155c05e8298800b146428e83ab237a0014650841106e2327a208c3cf018e146c8a1911d192632640228127041e1fb42078ca31b1e0f846524005818e050c13e85190a3a0eac28d812b000a1bbc37687010216001c07483710aca1c941e784110ab61b7a2b2cd2b228632ca002c12b018e050c13e85190a3a0eac04d8005001201ec08587030aca46ec64245658a32146c39283cf08223cec2adc55b0aca312a2b1cc791a7a329c06385630146103c5c98d4e8ac704ac2b1400f8a361464654851f0492187443881ff001e31e469e8ca71a9e031c207812b0146158e3778701021603a41b88cbd228634c2007d1bd2386033c2ab800f19f64714650400f819e155c207800e8aaf3174632812b0aad003e067800f18ba3264023820f035e1fb2007c51b0256003c6328557808e083c79d870302160dc40748c6b2286317a007c0a30dde1c043af810b000e003c3f6839d0ac6155c5e144a187c2130a208c7250a32146c8d68c4d18762ef462884a10ba60fb4266840f08223f52392c51b0e4a46b41cc8bc70fcb154c5e147258aba15545e0839918251b8628d85190b9a190434e86fd19521a8c270851d075616ac8ea864f02da02940ba825b05ca1b843f2872506f621fa43ac5190a3621d243fc5190a36349c6749193059e21d65658acf0ab22b323f2c6410c9e0b94392837b19391c96326864f04520cb402e813502061f12370c6410c9e1bf412d85cd0d4605d4172851b0a321a7465484e10b56147c124828d0c3a1f943708123025e04ac1968c9c8dc3146428e83ab10e2084c8de86e1192e329c6508c99195e328a370c5190a3a0eac43882130c82193c17281b10dc2011c39282cf19c921c68e38d3d079a353a392c5190a36011c43f887110ea155468242138426407467a46e1a37a1b8479d87250e063ff4167810b001a073a7fec6410c9e0b941bd8ce9065a05046774d09859e44c2657c523008e06dc0678ffc995318642bb46fd8b9a190435185ab23aa0994131816d014a05d437e4c9b8256329237ec37b0dfa04ac25c8ca48dfb1bf41be8c9a8dfb1bf403a8071044a130c69046fd8c9a193c28c851f0c82078c15f82e11a12040c3e2805d0dfa03ac0748ca88dfb042c37e870906fa0cac65782e9023134261be8371228634228eac03d0072099a8e9c0c723a301f404d51cf8a32147c8aa51cd8276130a8d5d1ab15a9472e16582c9192d452619391490655084e109820f19c9472601b803519d5471e1e883cf1a693fee0db8ffaa38746f46518d3518e233fc09583cf018e470a8e2c12b2387011c10791c18dc61b7c37791638dfe458a8dfc427075546f60198037194146ee06b8298a3730b5c8c84c7f808e010c63f51b7810a02ea8dacf730bf504de2fb8136842f085c68a820b1a09085e10b820f19ed46ce66d8d470a0635628d8c06d00d60cb28d7c07300ea0cb2388c5b10e2146b628c851b183230566078553182946ae2a98ad8a3532b342aa8ad2a34f146428d822d0afa01cc19651918a32147c8c851a59a3a346c2078c68a347148c66a4cb58092011465a51a1816e11828cfc6bb0d95467618c8a90a337146428f822703c5414e2db839920a5466628c851d0751447e28d911e826f09bc09b50218cf60d5481881ef2041108621083db074d465e1ed83a8a32b349c1bf8d14a32733a42918d1a9ad703746b5416181ba121a0aec16102ba1f128c8c22503c5463e10e81fea31b1b24731518b8cc61a8a8c4c5f109fe3cba8c3c5d50cd61742397c6670e5d46162768b66a3070e141d4518187fe118289cc21f04013e7e0988f9e867306f40ef42b9892a44e2121c2b904860ce283dc54f20f6151a8bfc531044e14aa8bec5c7074214c28bdc5cf04cd382632b8e08a2f3036c071842e8f3f056426e879e940719ac5018506880719442014f618b5a3d828bbc357097a0c5c86888088eef0e643bb51758cee17428b9c6fb0e3145c62df90bea2db1fbc345513d86f61a2a314c3750d15189e314859b0c4d446e2f884ff0e7543e63ce8fdc8fc31a0487c44058bae144c2ac87e0880713642028402a04719d481151058aba1a1a7c1c51b1f054366404876d0d0d432e364869ca15f154c2e98d16a0e73784343506f8d0e41cc29b4f7b856203d41724f738eda1f7268bc5b51a2d3dbe2b485e70c3d3cae89a85d09d5b1ef43d147778a4a104c3bb87be83cf089c0f34eab87be0eb2749c29f0dcd39ce1c984129c971a0471bc2ab0ca538d62ea85b308de17e2716c6830ca51c462ea866b0aba1c442e84e21839641ba70cc64b05bd2906520880a8f531ea43ed46858d0a2022708c55d0a4e37843444e098aba14926f0c7a90fe136663de90f49b030ac408882e097b709a413281d5048200b2520c7870bf5280e7a886a68e9f1d3c35347ff82a2419a397c5c921b11c463a785f88e0f121424680d908c910d613981f081fb048407dc0fd01f6194a216c59b0b4a10ba214c4350b3e10b220fc429083e16ba307c2b904860cfa086c3c707060434383839a8c0b16842d6843088c70f8c246860f0c0a16ba22ec6670a610a2e39887108407117423141d18bda1b1a09bc6e10e5e)) (q (ReplayFast.packedGroup 6 0x3842934c3ed0999386e73c837d1c35499e338912b2435319629f8223236e0a6463280e3085149962d8855d1c121ea42fd5263870e16ba930c59b0b4a10aa92fc38707554976114832a8a4b19742d8855d09260e641f685251d5a133292dc5d90bf539ce739852aa4b348b491d83a4a4af0e1c1d252438cde1a2a52eca5d24862782924d24915ba0c4c59b5255843e07fa929c5a509b1489e2ac9226a15f16c42a990af0f5243ca928c46708511e4e3c987d8a49f0e3c2d7524d84560a6a52ec28704fe2972925c559189d492618c831714e5491e026804b03554916698852b07b248f21c7c38f093d490e14189548a830ce42a0852ca48315fc296523f874a48f68bf857f0a5548ee916807507be077c296523982a20cea7d8cfb10b4e3cba91bcd171ee6480a91ac69309261f9a919c52d1e9214c2918cf730d0d48be19582e2a45b14c48bf81dea4570acc1b18340a45319ac33a8bfca2eb0d5c8ba5079a04612542799079100d489e68b8d998fa21f62520c55d0cae16c4520918704fa202c6cc8262a44b0f642c05223846e0a940f7874785ee09d47d28746a053179c3119029202d386631f8e18a12b08f484a52218506290290fc0b7040548763358677161d486e2ae9202a433173c21952038ce2480a90bc03d00ce00ec032832b05b945268a482de83ab00ac1c691f4839307540e4521582a2484e15690668d0b15743429186a423183c83381e0a41f16fc7e6920d8c7e1a72905c22d0b0129062ea85b1230e1574520520987b20eea903c65f0aba47fa8aac5cf22f645541324fe18b9a08fc7f046e18aba1b828ffc3150ce21a228f1c69123c50b4e09c82d2a2ef19ac8bb51298b9644a2852c4ed2149411e02890469c5b3f1c716518589d24612830c65d20c147d62f69206a2eb17548ba518b8b7e47fa801c04d200531ae0968c6a9eff14647bf4d0984123422609c1391825457605f915c8377145c0dd45c78b8e462a8dbc0db23e9460e09f84a099270ffc6495131841244c2704c5b11c113dbe2de8f6ea25b088c89647d38ce61f4a7e6c5e91f991ed634a87b4a04f1a0481343d387a6460a069c0d3236d46261b4918887bb0f748cc41d18cfe0742859c6672165412e0de904a9f330f4c7cc4f91807a3e42903c67f20f548162b486caa3c7144c7a18fd09fd30d947d842b18562478a7decfbd1fd2055419f5203862e1a228c5c4e1231548063648f70a3ff1b243504573836a06cc03b43a38ae60e8a8bec66703ba14fc8be8241047a00b4158811105c947f61fc84dd09a947ee6988546a3f3138483b51f78d06153a7f7c2291fdd47d6111825b053547ce1f1861b23e308ac2c047438fce1d0c17b50e183be43840f0516180ea01bc148409181ae02ec8b08090a3df08a4706832aa3db170c31151eb8b4e16b423251e9a0fa15da8f3c59b0b4e098a04ac095012616ba8f2c0e10919478e157802ca3c3114c06c8486a3bf17ac1fa85c10b5d400e0999002a3bb0abc1588fd2a3b7138420e51d982ae475e0aa87c4a38f0fac20951c587aa0ef27abd14b01de3d5a384c6f50e1202d40048118a387176413c51bb86c6434a8d6c5130ba61f428c9c5c523153e5685085cd0c8a1a8a7accf950cca3d62202c679080936b66d68f11087a3c0a8b5c5e70a8d458e79c84f6a24b06040c684d4a23b0e94698838708b543e62de852ca1e30eec65183be81ff040407f501d80ea130a38bc07f0182049c89284e70e2d09a609d84be84c309842d082689eaf3d5c08c4e2d804e3e740ff82b71c593ff61ef83a8897f0f9425f4f7f855643c2698c38507a60e9268cc0cb081e0272683c07d013933a603d80bf016933960a0832a85f70c0417d8652998f01248b54cbd83820af216cc015003201da168c2d905a2194a657c6ed22c5329e1f18f7e85b708b42be42d3822a0b4c16d8652994717bc2a4408b8112022c2d74c9f84e602ca19cc21b06711b9601986e488ab112c22a85ae993b0f842464c998be21b1a64bc3890755324e27d84d098d703ac166810a98cb01bc03683a90056078a0e9c209036e074a626c22d044a14b2625c06b00de12fa609c2db0659302e03f80b297873e2c0ff4bc186f60df46834b9386f60dc468c491f811a1f1243fc49321f1203e8e58ce9059e32723afcf390d551c962fb8cd88dc315646054411881e032c05140058dc2001420846fb80c2017426146e1800a173432086a309c216ac8ea869d0c8e193432785190a36147c0b4817302e2099c132822304fa32a48e780df05c20c4409e90bb05d207fc14c85630d9218742b2834d2286063482280610986146428e83ab0e4a1d7c3878d5b0dc231b469a8c851a7601f4065843f0df602d23afc5190a3a0eac40786e1194e1d7c65e480f994232cc3afc0eb024a0462392c5190a3a0eac66386e119811bf6165812d02151b8e09280e902311b8628c851b0dc2203c3ac83808dc31b8437188d1073223e2371c5551fa224f2370c91f1fa224aa2b2c6470c9e0c3c81a811f2085158e323864f0312060c18744118972336a002c5cd0b561b8413386fd239e190434e86a309c2137c111800505ae146428e83ab0822156e1bd8d1a8823092437e851b0a321734320869d195216ac37082670446473c35184e109be00140b582d70822155a007c00f0ddd155e1bd8d26882300dc28d851f079e) (ReplayFast.packedGroup 6 0x384491a81cb053a0b1c91e40918b9a4ae404885250d0206a43318f7f06962cfc53a831912261e848c48b390b0b139c817434b84920d2c5bb8a8309260c6448987a10b0a40421a5c65908de48fc3b1891306320c741bd8a7d0696143424987550f5a129c3808fc5021603ac93441a983522d1459f8b41092615742d886bf0f67462459c846d09ce141235fc6590f621ebc3de87630eda149c253868f03960b34082831105ba29d20d4c1a916fe2ddc626858589ce46245a941a988de0da48c4848503521ec42c292a88353143428281ad06e20df42718e850352035c1bd86bf1d61161624987b10f5a1ef47e2929f2022139c5a74525a572173432c921b0cc614945a28b3f15be124c33883170d16244c3f887dd0f16128c1c990b30a560c9c53a8551053e3edc91a8b430b0a162c68f907f0bf61ecc1be8cce8a4b198c2e6852516ee2ba418b926b92261e8482a8b6c8a4b198c2e6923f12263cb4292523f88de16cc3b987af0fba14341be85ff0c06163c739c5511ce5486e32c8f49168a2cfc56f8b41092619c418b8511243638443f881cb0f1648d4253829d058e041491eca7521cf19941724f49a1ce3d2488ec65916fe2ba41cc86710d162ddc3f8849325293d262378f4906fa4474572928313ed44762d986590ce249ec3458a150fee176493550e7862e0dec7a48ae8922719643b1876d0d1e1a2c2a8863312253cb621290b30e5e077493b8d3107be00ac8fa8f2d20ca41861308fd582ea0b727a4c65908de14343d887af0f7a1db49518cbd8ce2439a626c49320c1149618c831714c102460488143257246242928b45167e2ce423684e72239149604892b902864624242814f06d232f42e68f490d2e05a42928c4d09723f545a98a8308d24b727eac4b908de3b741b68ebc989b46241b491b1189a386c05d832d053204d40d584e31faa2d4c5bb8469223b1e749424fd588de3b741b78e948a4b0da4292836d06320dec541846f1c451496292849309222d9a7a4c4b91e1e11bc2348b529c3746bc8354cbd8d02050c00286590cca10941558e4b1efe05ac17082e5091e0c440e58525168a2d0459e866f1c21149696f866f16da2d9c2928b6881234ae40a1814d029e00142e68fd5062e4b8c19392e10cc6464c0b4816d2512384c65e8f49012219fc5a28a75141649b45a14cbd8b4e17b435b86b123aa099c9238cbd0446075c3298299005a01bc1c4923c812338349448fd525c2198c00285cd247e1acc09081ab0122035c14c807522fe363c88e4e139c360dbc1b88e12a47f3d2491f52899faa4b843318327062e00142e686b50d723d2491f8b4514160a0c927c4b91cfd3d267a48cbd04aa493c3294f4984ce14b4298823d04564a247a4523f8cb249f41308cbd247e075c329802d03aa0e24295855124061fc47e2926914fa284c8108b74a5c34b845a28a751682481c50552e3828610940b6816b25c60b748f78260a5c70c5c3388659039607749708b451c222d02970c3170ce24b7c2498b7724f62dca96fc6590d161fc47e2878b24d2128c1cc8b729fab2ba456f8ae313ee16cc934846f050617647ea523f80c2007c95d923f206d4b7618c8ebca40f0a0c2ec9206a5b70e646165279892249e296cc76309454b5e95092d5a58a128a8ebc5551789057e32382b306c648ac0af903523ad4b4e39786191f254b460a890d2a59f34c429552cd8b52194a965c5ef0a8d4b261ff84d4a58f15447b452c58aa20e4c29552c3a3122fca960c91712322b148be8c38a57f17943c652bd839609f41178262a577013c028854e8e5b07c4396870ea5730d9c7f552b78e161c5638a8148a56b0c5c92152b386320c5c53752b193e209fc4b452af939609fc524528589264a12956c3ed082909ae4e68c4103de09aa955c5d30ab219b429c52a996e61ef494f525187264942297c5c90a5d44468888118a54f00cc01b84aaa54b156433686889f630d947d852a395be4a7c5724529a09e14a2875c105094d417e25187910c793e4e33390b30e5e0774875905f189a0f7c13080a91f250ade15b802ca543196494b5231a462345a2a6c6830a99490e32c92429f6f19647db528f8bae4a3a94fc3991c114a761d48428a537050c26a52998b96476a94bc66f0d0d4a563c584a29227244c295529380e64a460388580a51f11ac2fc47a98bae15742d8839908d638243d485f8a1eb0e4c3ee84330eba43d4940528d855642cc3978f7f20be31343418f48a51715e492e47538ea649a2912c549244a153a903c5b10aba46d490352899a6241ea7dbc5130cda48d20e4c2af039118e624985d9046e1a542d992691f6e18c431c87528f4f17b433f85488ea71a543d087a7200e1d4c943c595066945f68be8f7ea50b0fbc2664fb787da3eda941c5d924e1072611e81c8a503167c2d68266a4ff0e2493b52638a321724859926324ed49f601e803904c149ee32c83992436378470452678a221a541529266a4eb07a42a4445d88ba49d42964f7fa1661cbc7bf838924e949e633784b2a4ef42cc397927587be0e92939c3f5086143ae33390eaa4e30e64932406b80e201ac148526f81b602ba7dbcfb724d149b62ac90209ec301b4035832a88073d84201833ea44f08c42da85d9244d0d061a085a70b5a1b1c32484d88e87144c33d81ef0e8549ae3c385fea4d3124c9344e118b62)))) (q (q (q (ReplayFast.packedGroup 6 0x196433282ab0c6228941a882370506176438b838106220b8408284a70f1e3e9413a81e906d20c1a1c0c68f0fee1fc43fd87871f8a1d642fd86010702161c28184c68e2f176414186810aa215645dc85ed0a8e15241d781e904ea1ce436d82b9175118c632c855d0b6218c4347831105be1d5417046318fee1fc43de878b0a4e129c0e5810505c9105e24986590c62499c1a1841714c518c6249865915ea28941a782a50ce20c5c65e823705061fdc3f887ef0ff63e947e28f4d246a1d043ac91c30f6a164c17c8381098e1ee438b44178cb2499c2ae85b113f20a0c2ec85fb0fba1d743b1876d0a4e129c34781cb020a40b219ec63101220cf420b86810faa14841a192c1068a272a3eaca49046e1a5461c85110b6e0e643ea918917c91f5623483eb0bca1f548e3441794920d4432c8b21054a19c418b8cbd0fee1fbc3de8741068a0d0c17b89cb158a07a40f78f2d187e30e42f6867f258e152219ecf49067a105c8c483451355105e7a486590b9a105c331928d06861afe8c48aa4882f1a047a483692312105c5f5433d92461afc33185c5067a0d144bd433d8cb20d3c1528671062e0cf44898145028e1e8482a8514882f0fb42498399189a128c271878f0d8e1ef43ba85a7082d1afe2e689230cc63cb495989130f4249a482a8145028e14541a18a6e8a2b124c32c834f054a19c465e87f10fde1e2c91a8741254e129c28a851705ee0be402386be9247248c5948c4d09ca2c62491c4930cb20d3c1528671062e32f419e87f10fde05140a38fc50f1648d43a09055254e129c28885150a2e0be449186bf8d9a049480046318d7e18c24a3c7870f6118c604889470cb20d1423785b3129a149431887dd07d61db44d38cbd231225da4a3c3450cb216cc23783ed0c62413c27382c7129e251c8c48ccf128118c62928f730c6125be2e985590cda48c24abc2ab05c11dce27f81d08d7f024432c85cd0d7e1dcc16389570cc64a344b7834313dd25be23785b30cb214943ee876d122618c418c83eb23122a7a4abc46f0b66255c3fb9189148e2f8c1f5863092af16cc3c38a470a4b0a0c29242c78cb24a7c2ae82c70f7a18cc3fb86868ee7024435f87731e5a255c18c831714d51dce237877313fe49ec52347738b66196414185d90bfe49c43ee8b1f0ea71db465e46bf88de17342d9865909260fb435f904f058e139427387530c621ecc331928d0ee60c644f647b3a31228ba318c695046e0a0c2ec85ff0fb61f8c194815b0c6244f428647538cb21afc65e846f209e139424982c70ea63cb44ab831914d11d4e237904f09ca2c5219ec4930ea506a68da920281231964048833d12de2d1459f8981092606a456f87b30f621ebc3c3876309460e4c5a08e731a2d2d062a8855d20b22d020d4c4930cb219c418b868b0fe21e2c25384a3072606a45a086630b8a14ac2a892371ce7176450541a9862e19c40d4496f81220cf44b78b771ce646245a98f4988d2139c8274e7396ee2ba418b911d0cc61714935496f81220cf42d9846f12de26241438e7315c63d243ee87e30eba056c94f850d16e6198c2e2891306ea0a4c1b49189090a3a127a4c5ff0bb2284a739c6590ce20c5c93d868b16e61db433185c5247d25be2378091067a1a4c1f6904f09c6139c4b78369231207444c18a0d16a2144c913496f81220cf47a4896f08de16cc4ab83171ce5413e3ce87f29ce70a1c4fb85d90bfe1f8c0ad837b0a1925be4b78ccf862e255a19ec33d1853054488445258bb217fa1a5c03f007a14c219ec525067a0d2c4cc836702a2434c1a48a8e86971714331834b12e20d9c0a890d30692298a1a5c4930cb219c418b868b0fe21e2c251839302a2183c1a5922c867b196419e8af917662eec33883170a221a2c3f89235053e2d3c54a433d8cb20cf44cc8af31762157491b85d914450cf632c8493067a0c4418c831714c625c457a8665055a42dc2da855d05be1d5608281cb094e413c293433d8926196419e897115ea16d42ae868f0fee1fc43de878b0a4e43cc25381cb14c6041487b433d89261a4c32c86710d161fc43f78fc506ce054419d833d053a192c2d386e70d8e164c27184c68a4b1d5433185c50a4a30a44e5836702a2434c1a48ac498531d5433185c5232614944ab831106320c5c53590b702d60d9c86949578b8a198c489923e8a4b255c83f84930cb2244c66787a10fe249a43c581430946183c1a5852492af0fb424986590b6611bc35f877306220c6418b8c2912ae27941b382870bb2090c2ff922d0fba0e4c96c4c29892642dc08284a70ec648fa3b9c65912261a3c3b98e728eab19643aa8c291642272c61c8671062e16ec1cc868b0fee1fc43de878b21da12b40e581cd020a43dc5624c2988de45fc18b8c28a2ff16cc4bb8b1f050e4a7c2ae875d0fba180a614c46f0b661964338927b0d1627243fb82870f0e17fc2ec8a468eab19643aa8c290fe2333c83fcb4f2565333e32c92430d1619c458c4c2989263f143c5905509460e6461447558926196416386bf0eaa0c6418b8a6d169f0d9c96847558cb2490c345867116291afe23785b307da124c3fb87f10ff21dd47e2878b02b6105493484a70a1a02640a18105035a05da292c39324590d2e156833f048a196425384a3020a0e4c85b917f1ec242ec0578176858f19641cc9051253d06a608286590a22) (ReplayFast.packedGroup 6 0x417a153c517054e1b9a903c0a707f610c2098c131024143b632c90eca3f7172c26d86a0a377077483051b58cb20e64704517f8bda19fc93a4a6189ba29828bec5e72059459e32c9112a133172c84c44cd9f8a124c26685932469068e026804b0345150631f8540a2a316f42b4915086c30d845dd4f4f86ba0a9426884d709c6050c7a786aaa2a34b3c2a5508987d617e48448442a25716fc3318d82a23b054c7ca5111826a0482839cf6517c620242c590069c1315748398e08a0c719648314f4f9e9e0cd2884c1ef2555408e3358e748f771eec244902297c71a4c353880917c6201a87ac683259543b624892d6a1bf1db43b18659095a4b1434350d78bce1a0c81644a9892219643b1876d09524b1495050b7a00e1e842634fc3894e3f0c263508f87de4afa83fc5a704c914ae2de852aa0bb0e4c932502d8cde124436d876d0962422495042b783be48ec92042b5856a0ada754c5b71d51400626f84248a5b198c2964f9587fe3e527ddc5bf0d921a6a7cac4fb09a93cd6118827f21ad3cbe0ac84df067e16b426b4f2d807a00ec1724e378cca38da766c66509be1b52754c311073219643ae876321da072c16e810509593a4e1ac8bba9d0f176c8f14e73a0ba1aaa6c1c5e71b0538862e68fb30c3214b239bc5130bbe07bc39b46d58d3e1b543514e119f761fca6d5d18720664a7a6c1c56923f614aa691c7a50fe5333e11490ba98cb172c27086a3187f19143ff4c2989723b225f5c4f5205d2f8e8038fc521bd14ee2da853a97871d7c3f74bbb8bc617425cac683202d2d06365904095f312247ee4adf82a246ea1efc3df23312a0e13381bd17852986056817a949308741484a2f80de459a4f8c1591e6927b61b486810d8127a6340836920310d0627e836702c60d024f2c5690c4526ae27e899d82a647f24c9c5c108f249ca4b8c65922a232f24acc47907ea10ba4abc47907ea423a400c3691e5d1f561ed83ac8eb304140a181788d7f068c35d81a48b2b03a4092911083af13fc64c4091812213840eb91930b96476c3ac859518521afc1a1834913191afe5628acd12d21a4c28885b90d7e0fbc2c287a30f6b20044f845958eb21a042e591db09c202b43da895706320d0c5bf85950aa215543ea8b8492af2a0c1b484b91dc60d444f847598b96476c27092b3064e1d520ebc4e12326075a318cd8322ba36aa1c0c3811979075e2e591db03ae18c43ac88c912460d0c8c48aa0924711b443fc4e710fd1d660eb855d0b96476c270859509c20da425c836d1dc518c62e591db0c621d6418c85cb23b613842ca855909c2172c8ed85950aa2248c1a48c291315248e34085cb23b6138405687b516fa1f562f681d90a920f4c173928108651d666148a7e8c63172c8ed84e10aba18c418c85948c63196427085cb23b615742ca863105261f541438e9f0eb23aa23eac959127e0d94141836d1d0d18c62e591db09c202b431889e70f6b0d947ca46318b62157414185d90c6243d493245958f6a46bc70d920b1e41075e2e591db09c20c9c0eb85950faa2c7c535855d06321ed23eac5cb23b613843ea88c986862b023eac3170aba1ed22cac3430cb20c9c249859514da15742d889e50c621f743b692a114d11ed63da8ec28b2b0c5c691827483af19642ca85cb23b6075c58f89ff14d615742d883190d1e3dcc31841d7997a1fdc3c381d70faa2dcc1a492b913911f5618b8671240e0d247088a13129a072c11f853e83af2b044f7855d03ad16562e584e10b2a1a8a3aac4b91d8516562e591db09c218fc193875511920c6476183490faa2b942ca89789193298453689e50aba16c431887db1f8a161488d8a648eab124c3498659062e32f46918ec30fe21fbc7e2833d0b0a1d543eac55d0f6b3b343acc4bf07ca4a423aaca7f22362a822cacd03047e31921c0c7ef067b19c474941d78b6218c2048c65901220cf40eb8bb309260e045dd86630b8a165457c9189172a16143d087631226129c1888319020a255c54a4595892619641a782a5062e09d448985950b261d443d083350a2b1ee40a281470a290e0624986590a2209d457c9189172a16143d087630eda129c082838106220c6454a84178cca255a1c0d243175509d634a82a50ce244ac65e41d78122075c13a8717082e1a0446488cb22fa0e0220bc34513323cb438b42758122075c5d8841715e609d438bc343151d09d65d885b10aba196433282ab0e2e1f7413a47178eba1db42938e210d1d105e2d8855d0cb232f43fb878704eb18c451141d784ea198c2e281d70d021c5c3aa87f1082e1d623aacfc50b0a0d0c3aa47598cb21a3c95083191519105e2a885590a5634c40ec84168e2f1714331928d07030d141c041138556044c19182e087030a4c4a2835105060da48c48485132611b474241d98bda151a0ebc2750b8a198c0ec8717068a0d0c1c081d712b51c5e1a18a628703124c32c834f062e0d0c4f482830bb20e020ebc5510ab214ac2968d3103ae47d420bc3431525076613a85c50cc6124c32c8f2d082e0d4414185d903b20e0418b834512e107662a885590a5614b469881d923ea0d144ce4417868a251213ac4170cb209d438b834315211c5e34a85110aba16c438b831913d208dc2ec86310fb60ca41f78755a3122a2238bc5b10aba1a3c3fb87870c620d0c4f446318506496a13ac6810926)) (q (ReplayFast.packedGroup 6 0x13b433a8e7487032d7c7db8f3916d62e1c25c866f0702285c5c44381970e19645b5849116861b244f48d5d1ac22b9c1c08a809f6f2d0c5b58b5f09221eac3c485cb1f6e128c1c984e11ff62dd4272850508ce10ac1f483f50f722d443d2846d101a2e1427b918b1711407e25c8f229ff713842e58b6b13560fe45c4842b09da496a7dbc66115034a645404ecf93562dd2710c66b0d4d367614f86610fcd34a62748e10934b19643b1876d094644143438393134a2df250bce93142d347e2f18a16987f16fc3114bf1843a24a60e18f9c8f9308247fd47558e1a1cac6ce474186962ada266c49309450d2e7f3875506962a1c441888502b22b24249927b12e21fdc1c983990f922b447b890590aa2481456b903113e90d2e3aa927b0fe23f143fb87bd1fce24a48c984df06962dec82a8b7086973f9c17483270eaa30fc3658671053e49ec3f887f70f7a24a41a485bf0cc60d2c28c87ef0e82102432c8d1f09263d247db84cd12e2050c1c9860f20b248b4902823f20ce24c49078bf09a3f464c26f8663139e38841748a4d20960d548a8901f03de310a494c78b0cb2347c7e28409170624a44958159250a30b268fc39920e6441a61fd27b0fe20a7c32c83171fce19c47678d29069248d426f89cf16f6236e61f90fa8eab0ba4193929b053e196418b8fe70ce249ec3f887551692236c46f8159176e48d425c8d1e8eab0c5c2708754a5373f9c5438a99110622140ac85cb2082138456486cb092649ec4b887f107263f142c28aa920db0fd423c842a93e31a4c82a849520d905660ac84df13e1004e00987190291483e15d90e289e312542788fdc9fcf4a7c32b8317069e0d8415284d10ce2450451e8c11241e3f9c94d529f86c2134451e8317069e0a943388345068626f455b9001241e3f9c608929f228a2ffa7f3c72f0aa215a47f38c16a53f144413a478d87da1e32910c4b706721522907c6cb24624a7a887c359244127962de89e4a20f197488349598b8225620afc5ab02bd3da632e8f68a1e716e48794f378d92483a0acc4df02b20cfc322910f1e6d0b0632d82c0a54701b42c0529f89a20d8494dc3451379471e2db91c6a52b18fc8c6508b8aa2422a948c3e1090d4a362e686a083b319fc0ec528988f2116a8bdc23d22f5422e33f909103b2138c84552878ab2155456647e98cb21f9c3f45285977e415461e44b58092011425a523f8ec61db487651fb8b8a0d2a8e3c399238d37862aa90631bc23e6a8e3c469238d443e2cf86a29ee715748828f73221d476e53087a0a21f175c23685f89ecb174c2fc4a618b8a198c32c87630eda1ea24d3c393134b154482c47e98dce1fc43c487a9a5aa3e6a2c8c6cb20ed145609287a889a3134428a86c90b7e0c5c17485910d391ea6074910e8a2b145426885bf054a19c493d87ef068619641b0869509be464c20e8ad10a221b9c2488abe8a2b13442df82a50ce249ec3f8878b068a0d0c28a865906c21a5456489cf23b62edc3d4849118491ea62518517072642cc61e475382a62982268c4d106c2145493d87f906860d140ad8753134a1fa48fd84df1ee21a8434f85cd0cca25744b4895b0f5225923f4c7e9013e138c282846d153e48c44d347e98fd2272a4d2c3610a2a3d9426f927b0fe2196433882a50d2a269424884b91aa61f9a4d2c361062e0d3c26885151eca0d0c1a2875305d2269435d84b91dc526968c9899d090a12e44d29001064e2aec54e846d1d7926964d289c313821ea44cb4f6586860d1404887538d962f3426f86d50d421734332896c89a30d3c18b86590ce20a9434a82e924f61fc43f783450a2a13443a984df09723b246ae83270dce1994248869d0b9a26fa5e6c9cf24622b223a9c2e9054a19c418b834f24f61fc426884df0ea3024436544d189a21a7c2c8c66509f30c9c61444d19e9a196434a86cb01220ffc27c84d109aa123c0a192870fcd145693d87f11f8a0c5c32c8671054a48d426685930a290d863a885910ea63d943388361247e13b451f47e9a4622b123a8c5910ea63d9427484ed17f116463a886590ea63d94271835d0ce217442c58591054a49ec3f882751e9a123c19a814309be134a3a8c7e907fe137c3a98f6509c60d7433885d10b221a9436a86550ea11fa63a98f6506ba19c42e885e109da2f323a8d29b0ea11d4e404876d24f64a1484c8809062e201c1a287531f8a1db435286d509be26cc4ca92270c5a1fa2942c8090eda195465e47538b9a201c7e28671250a40048ed87530c5a195c32c831725122e7c9138c00a51320243b6872f0aa21a32942c5cd100e3f143a986550c5a196432d90990d462a2c26f922715591d4e3a98808a5071964345527b8cb232f293ac5eb08bd18de31b9010a4e318b4808526b88de16cc2ff5267845e0992932c4ed0a0d27962f389e4a4b7119c28250e38bd6438a920c731076948f628885b7247948fe33886590fbd48f634a85e3046e1e328ffc6650d3d41ce16784ac9e9f196c8ff47e98ce21a2a3efc2a50d2a13a424990728ea30d741528695066a1f7c7a787510b161fa2882c657220948de2378a88a0af17842778a0295f3415c27a8af8a2a3179c8a852318b9a42fa913c4e920213d2e2778f4aa0af178427a86ae84bb134c26a864320ad095612a825d0b5d152e2f3854aa4371814132505f8b3e135228bc5110732) (ReplayFast.packedGroup 6 0x155460e4e8ba3b20cfa710c51b0a3e463c8ad4de1a34633226dac16f02ca410a6b2c1850615354e1668cee95b71b2c56d4d1f8b3a19040b986a297e701a403086470c9a193c320817102d2411256dc5190a3615dc56d8bf31ac931660b9842a98a3191c326864f0c8206140c09044988b146428d806f00da15ea5f9c51b17e530ce8ca8ce09833139461e4bf397e615742a98c5697e7146428d924b18a92f065e08cd106f233325c5c22303c11c96670872519992b6e5c58adb0b3a2f1e36590be971700141a489e0966b16a428c859d0a3a0f6c48fc431075503e607c891e8a7319b432b855520ea14e256cc3e3253d24de56e8ad10aaa2b5a49ac0df1fe924ce1f08ff092130a0c74541ab816e487c07081aa91d309fc1438842900719ac2748659170e45b23facda908823c023e9cf1b1e1610f46da47cb9dfa39a429a857f1e311b162f883f508c91b0e2f5805100960fd440146bd8cda1fd2358c5e11c4118f62f6867f257511262f5859f0892187a2d2c5eb07fe13ec22d44d989da13a4610427b84623f7a0b1c27b09b2058c2d245e58cda37822d2c939126e0562201c8eb11d200b20b1c4e309da058c484890b080509ee13d836709b313642c8c4df223909ee27185911a3e138c1a081d1070222cc45885910c7e19a4323868116da2ba426a84eb04f62d4c3588fed07fe456426d869916c22d142d784911bc225c45bf83930a6249141c881bf1ed5164627183410c92326426ccb6d09d62d4a1a0c1630682192c328920484f71b0c36286490b4a17c426c816316a507f62f282a5069e19f40f7827b0f9607f43a586bc89ab13545c5863d188a24d4499815889ab18f462284df1866306424884d518b219d434a859118a2144432e8b3515b20a8480388090fa5145e32e8516966b135494847d38fa6135462c8c330c7a311427b84fb17e51f4e26a8c59186613b425c86cb1e4d135659a87d3028618f462283f909b613f426a4b358c7a311427e8bc718661f4c0a1863d188a12e46a98a5b886e13ac23484851e211f4e3e9863d188a2cd452d8d5397e60ffc26f84d494b7296c2758c32966b18f427e8c4494b712e470347d38c7a054c62246bd8d7a111231ec63d18b213a43e984e118322f1c3f987a5101a296c7e849df8d964a323e9c63d18b213a48c98c51183231345a08bc68c7b18f45c587d32572277a3e9c63d17160d245a78ad88c7b4b1c60c87d3178e1fcc36c87ab0c7a2cd46198ecf258518f660c92c724c6138494c8ad90cc20a9460c84930d26436c25c8d531e3e18f43d292c4a4c730649638bc70fe61e8436c86db0f5630cc86d8f6d189a0ebc628834513be3b3c2828bf308ce17c427f845b0b5a0d0c9318ad8a58f139461952c589fe30cc2788bf2a483490402c51e38bb608cc2dd91e2a22b173411f91150d454b0618381910615296e1ac8a5a9fa31ab42f18a5a8fa70d0c94c8ad88b133f442c487d28a5b15a4296427b8cf209ea95fc17105c94ace96684d8a55719cc35752a983f647da12ec4df04b94a7e28d85190af94a6e332904b1f3a087c16f4227844e078239bc23104fe1cda948c6650da909ee2ee827aa513021c016522f8bea1b2a892c3f909b6449223dc47b23413d7e3328d810222449c7af4f938cca019c01e803b00ca48ba380c5031db917261cc90a685db17247c9428b89623b4c1da82ed05160462029c7010d9e014c08552858106004a929c3f5251148962688a12a41f011c3e45205a4a61b1a831c66f07621774831507b8bce41ea8dacf690f7a1fdc7cd863320a5458e0df8246a26b0fb43dc8bfea1db16b42154a49843a0a6206bc0d7149142362a883af03b140ce8198fd0a0df20243b68f9aa0c715548374b878db24232244c58509122e1a819d03320c5427e1a98a0ea10f17842f18a0ca0e7179c84350238cd6408c89a9104897b0d5c25e50318bc60d643564ffb8cea2dba7f2c35f0d59064e0c981769f77054c84f44ab89260e6425547c78b620e641f687f308de1f1a3efc6770fbd3ede2ea86ac9e2f154c7b2480589fe20126fcc3b920f5347e68f86c69ac30d9c84b4d1f82a6494a60ac3d9044e16025c4d04b03b648923b0c6110b5d0e7638187610739280e74988090eda1a2c2f1837b14052e1e2f084f50d4d26961f789a4970b0f4c22f4b7da2c61fba370c6e118292dd623483eb21012dae3f98ead220d2d7e2f8845a96a31eb43d58fc51e72489c31986aa95cf10f46fc49a58bc241e21c0cb6b070235845a889a509fe13ec5c48ae716e926965b589a5171213b45af8b750972137c78f4b5f96d626945c4838115cf0fb468f9078934b2dac4d286c9231a18fc7dd84df16ea13947f249a59ac22d445b58b8516fa1ebc3d58f39142e2e248c48b5f15ce2e1c248867d13492df61c08b8508de35845a8840916d63c5c5ba83ff09f62d7c28284ed171217c48c48ae7170e19f48da8b7d0b8a198c922845b0e0e0f6c1f190589e2f0e042378b6b09ca1412767c46909d614126b0c38107d611a45b584eb16be42042828b7d0f5e171433187630eda43b45c34b4388d213ac21b84091e3e3c5c625929087032dac5a18fb70db23ce41c08b85142e2e245af8d6116a216147674d6196863edc1c08b8516d63ce450b8b891d9e2d0c7db8381170a2dac79c8a17171213fc25c8d5d89ca2a062708f1e942f))) (q (q (ReplayFast.packedGroup 6 0xf0c64280c3017e1c9a1e1c04d0a36147407c8cc106620e0429a8d3308b20f0a38ec71d05fe34ac09a804d05d2011c39487c919d606dc21ac435033a32123e4c22d0a32147c01e807715b20f1469a86df01960344393cc6d225a342a18fc20b041e342c18f8d3c8e3b04d402685190a3601bc38e82090416083c6758d0b1a7a3fc4834471d817a01bc02385190a361b7c2bdcb2f05b634f20c8c2e90e16064225fc30305d206463718cb2822f011c10786de812f12fc04b831103d21c7408b81911966165465081f382e234e20c8c185030634ac8a98c84822f191c3278d64812f07cc04b812f02523354659804d01e2060c6da4097822e025c2bd820d008e146428f8191171644b41248c6d00621b7c36886ed0dd207c4005809a8323011c67591c9036e1c9a04bc57b03e600ec10680470b5216ac28c851f05e60bbc6598d2b009a03c43e284bf0336064404b8cd5190a3304896812f0f92302c8e490ce8af715ec69f47c98182401a0f9c3110e9a328467582cd036e04b48de820d008e045c69f857b0da21f24374824903e6311469e85351a66447c1eb8d368af7146428d83c5165e15ec69e4b2f878a0f2c3bcd11f1a651d36327864105c2473a38ec2bf239e0b24675431f8a32146c6548d3e850b0f143bc8870822f08348ad8ceb036e0dec08b8cd50dd2469418f81f0822f1c7408b874d050912fe179831f85de32cc0c28d2a850b0dec66a915b19d6015410682c906da0c7c69582f3030a32ca08bd15b19d607a418c8317097e045c8988cb3050a342c5978cd506ea0304695900783363212597c3110c8e193c0c18c85018a34d48038b2ea2b7456c1bc8d0aa2b7146428f912d18da0dec1b680bf19aa34ac0c48c84822f0c440f4811722b60c5c18c8ceb097e44c412482851a160dec66a8b2f1a6a032c6368c59018a321262cc5a90b3a31647534b2f8a32146c8f98d3d0aaa157469f861d165d15ee11586190af5472e095810aa36b0e9c1008d1b06ff0dfc68551a5841a0bcc0f851a3829e1f128acc35713ed454e28d851f04e6081467d4db5807636d289cc5550aa61352622c6191889080628d851f043a080289bc03b0a3e147404680f300591d063a08adc988b3114926415f82be146489b91390036017481b8885022a203a89cd137000a44e4441896d068a2b6c543513986920d0c4158adb132144de0af864f0c820b8416f859d000a1a8c5c5817117810d6e33d85df06b6488a88ec64f0b3a190495f841c9ffb3ff46a04e8b9d16335a80ecd5b07a2351a210c5190a3a10827fecd4f0a6a33fa785c5190a3a13741d54e8b999614d467044bf99d6074c67d43a78a36147c89c415f82be193c28c851f0c820c9c0029153097e057c193859d0c821a8c09c82d702ea497478583a6897f057c25f8cf58282407419544bf897e356a63ccb6516223f9c60e4c339bc2338256dc5ab0c9e3a2a25fc51b02be08b428c91370af90b9657e8ba5179613445a4415f8b3a190434e8c7902be30cc17283e5097e01c494f42e58a3a057c63c8c330a322b6c30b8ffd000a147c11385ab0c9e355427082e502d60cfc88e915922da05d467a516d937a0d145b2515993460d145a44cf58cba0e648da916d1a16092c4f142e58c9e146432082e52282469c4078ad115ba2adc8da8a989867168c2ce8adb0c46356c1f084c3028204fc6194c7982be001456d85190c822e2c4ee861918f2278c4eb89bd0cae46d484c89a298f333d428c8c7922b231540e68adca2b314648ac8ad10632356c70d8d26a2b307348ac4c7999ea193c2ce8641083a0b94128817518f1456632b8641156e46d484c8a989fbf0f943bc4fdb8cba46d24eec59d0c821a7249bc22d15b11de6115929e82bf1de40af8f91000a2e2c2d5864f0a32146c320816d02ea0cfc1728937223a0d244ee415f8ef22b6c2ce864102be33c630e869c82bf146428e815f075616a42ce8fda82bf16a428c859d0a3610bc0af8fdf177d057e002877902be33c4148511da23a275a678c0050ef22e2c1148e21234a193c28c851b0c820b7c49b8f9f23952e2e28c851f17151de63bc91591e16146c00289dd0a32167428f841d19e13c2e28d800513ba146428e84e11fbe3c2c1d583991a16093c63651598b3a19042d1855115b6188c3bc91590d4533c649b81e5039a33c28acc5190a3614742118fdf02e63c2c1d5839921b7342c7fbc37d19a91de600285ab0c9e14644eb8779074e3e440b6833f22393e462ce86410d451de628c80050c8e193c28f81e11f220894183830b030a2f021d3c0050a32275c1d38ce70a1f093c63143a7800a14644eb82510496319a0afc00515b6168c28785190b3a146c037806d00c615f486d91590c46120c070847f074e313c4eb8bbf17da16ec2ee83eb02be2e0c34a823306521de43eb8c2c874f146428e806f074e147c002806d03c237841be8ff6a2b301bc28d851900da147c00281e10b52167406d80e322b227748cc91791fbe45b4291919584a231b28b6cced18c6103c67551598a3200144eb806302be44761a28b82a1b701bc28d851900da15f46258d5aa0eb3184666824d1991401e0c283069acb35941834ff799ce148c6854ff18a32147c01e82231fee07827f6c51b0a3e463a7efd1d7179527764f1855513b93f461ed91989e37191c327851b0c820f548234f0b982e) (ReplayFast.packedGroup 6 0x63c0a083d319ad07ce0a691a2831f001c0c781f2826f05bc0b8813683e73f441ee8d46839f146428d81ce83e33f4466c41cf8c3640120cfc303074d063e00383c9028233741ef8467018a146428e9199075610242138c6100f60274379873f08ea17d451787248283001c28c851d1a3e0eac1ee840922ba31ca09bc5a90a32167428e891e826b146428e83aa825b14641e940f382be2f84806409b9a9a10f46a24097887e11046a04087a2be026a006c05f00c24a7a003c087000e061c0cf8cd506e234aa003ccb3000e00346604007810e001c650803b0c8e193c0798097029e06643e28c851a56013c81a8cfb22a60bd4419400d800e32840f9800c81f3012c86e400d99aa34e409380ef000e32840ba8c6d00fa00348e986ef0dd61c34390871302320524174834306f646d468d8cfb237244c467540e387022dbc1d88b54811b185c2bb40879a72021c0038ca1011a34da04bc04b226d023609d84a0810f34d469d80071942140c0b88cd4801b0924128824f19d62e2c6854007800e021c68d8105042a0844685874d19d5001e0468d35010e346c0968007196603a4071810b0e06003439180d105b6342c67d8e21040100360228d35010e346c09680330a3614743818f3b078a0f241364007811a34d40438d1b025a00cc0268097026a1c0c0a08007190a010c36f871f01f233ac1668c6b02163304073800d039e465428f851d00724a2207cc08d1a6a050404b8087000e3214082864f0c820b8404381050e9a342c0218d1b025a00cc28c851f05ce466c0f28cfb1a7a092409b4007826a1c0c02680871a3604b40038ceb007a03e466080eb0596042a003c1350e06063c685808d1a6a050404b804d010e346c0968033059a31ac0858cc1000e003407c86df00721c7c636824d039d063e0438d1b020a1d346758c6b031e33020a0c0c5019e1c7209ac08d1a6a1c8c09a80d105b6342c7f68cfa826b023469a8097010e346c09680331e76011c67d813500ea3f1a09ac033011a34d404b80871a3604b479d80490ef1025e1e283c90ef102360438d1b012e33541bf808d198203ac0438d1b025a038c08587030e4604143a68ceb0a36147c69f861d231e0a4c67d82492261025e0438d1b0a36147c09a8097231e33ea09acd0b010e0de468d411780fa032404d40e3810e0b2c68d408d811a0f0c66a408d8ab6021e04390db078607c2043c1f1022e1bfc28c851f011a31b401c8087225a33ac167816719aa04ac08580e701d21f140268cb2811b04d408b86ed063e0234642807b01c6026a046c31f028207c408b86ff009610d4046842b19aa04ac657810b0492039c80d87c48857193c320813d1eee3bb218fc1f1018e02fc66a817f1909050615f8eed028234da071c24901c507c622c842b19aa045c3768cc103e231b418f8d0b01d61bfc25f810a88b3045c3768cc103e231b418f84591a1512fe02a91d1049224d218fc0c9063e474222cc42b19aa0afc09e8eec885733040f88c6d026a045c37691d304920c7c68580e38452038c14d861d1a7d07c6660845903e2342c25f80eb022e1bfc21544bf827a04d406e8039022e1c7c0928d3719660f847c0900319f60894675824b1a1107c609a803901d6045c37f822903e2042c0928d3719660f8480141f18a3e146489681f088b3330407581170dfe3354095842b82160afc8c881f1859e33aa09ac1f11a163fdc0f88d0b022e1c7c09a8cfb05b61bb42158c6d02e634e2215c31f23a233041e1c1691a710c7e28c851f049209348938cea83e3045c38f813519f60b6c37681f1190a0f0c636807b013609245c5831f19d50f0e28f8519225a33ac09a8cfb022e1c7c37f82cf1a1209241e18087198203ac085812b126a33521e1c5a90b3a49bc215816d02e6330466a80eb239507c608b871f026a33ec16d86ff009610d467581f119aa04ac1e18039010a1f1407382cf02150f0e09a8cfb022e1c7c16d8435078633aa21ac04b0452045c37685190a3e00f48c881e1225a0afc1248c6d195e47440928cc101f232ca0f8c1170e3e04d467d8ceb03e20f0e636831f84a234220f8c1f118b10b6e69a85190a3e034406280cb019e342c6428c6d19aa44b462c8ceb03e309246844135843e3f1a08bc70b022e12fc1d34117806633ec0238117026a32cc092831f03e21b7c16d83c31a690b6e16d83e11a6d0f0e06880cf1a16333c66a42dba0d634da0f8c51b0a3a0f140f889371a7a0f2c136c3bf1a6507c628c851b04d904d609a81f11a1504d609a8d2b0786033416d43c399f6082c09a8d2b19f6011c01985190a360f0c36f83c50af50f0e09582db830a3352136c2db10e104d609a811719f60f0c136925d1a150f0e1a681170c8e168c2ce81f11a16116469a85f707861b1c21a815f0c460d5c50243c386ee0f0a2fbc5190a3617d42fb85771a79116669f8cfb03e2342c1058117008e00cc28d8f751a7a2cbc22c86df019a030c38eccd50306321222cc12b19aa34dc6728327044a44720f8c229022e339469b41918c3a0a6208bccfb0e52146428f82e903220bfc08b84351a7a083c22c81f1036e33ac112800503c1116669586470b461b1c1ac815e886b146428d82db07ca34da08bc11702560f0e0c38cd4822f0bfc69582e90e5200cc28c851f063e1c7469e8b2f022e10d40db8ceb007a464411281e1212e)) (q (ReplayFast.packedGroup 6 0x4d4064886e86ff018c033817f053200f41d388b71f6620a41a4837e874f0d0c1bf417d8cd603cc0bf82e7007600e449088b110f2144432b835f05422eec4038f4d1e7a23ec0a1923502fa137c48b431f807600f416482cb1b890c1e01d803d1c860b3c6e7417f863e03cc0bf8211831e21ba0bfc2e7074e19ac74988090eda0c7c1838249203609fc0328067068a063c427832d0422395c0bf42118cae00f41088e390a461a221d3c31f06ff063c43e431f86920c1e17385bf031e0c1c18f91d5047e22dc427866b06323a4c404876d1156490c452431f85ce063c40b88290cd63a4c404876d1e7d0c1e0c783070686205a183c2e70b7e47542d3927d04fa00e401e928106be063c07985e3007e0d0c437887d0cd63a4c40588091f4a1b6c89d80b1060e18742178857247a0fb41f5886b10ba16942308863075e138c7b68868860f49f413e82e706be178c0c7834310fa19ac749880b1f4a11140f483611096019401c8eed0b7e00ec34e863f0c8a0c2c18392c1030a05da173c18f105e0b9c42185bf063e475411f834310690cc61cc8ef885cf20bc173831f8692204a173c06300ce17d414c927c85b719d427686a6859b0a7c0c8426d89262be2126c0f3103d08562ea85fa8427175468b4211807200f401f8e411aee093473d420790de157443c41f19e963d4435841d38c6639d20e7c4ef0d61067e2de853083231444804418f8192485a0c1c2cf1c1505fe18b8319109505be032806909863b220a0c3191d8504fe1d88f06827b11b478a413b87623db209bc0f3115d04d60798892823719b42ac8f9a820724ec44e8f931fce0ab445d40f98cba414a079c66323f5032633282ab1e59031e027804d0ca2192418740a389c6027a02bc5b70eed01560d8805700aa32ac0b98cba810b1134051405580ae06c402a816f02ea337202ac057036201540b3816d19b901560648057007206c402a80bd000e0e4c326864f0a32147c08180c701e6325463e80e9018a030c66c8ccd07c244b404e8085199230cc66582cf02161c140e940f38c9a193c08180c900ae04fc0b980f3018a12846a540f382e6031c64640c980ae03240b98d54819306c466d40c78072147c28e80f880af015c06480c71a223fb408d80f3018e015c05f81b1017a336c09e813524ba158c64841358452064208dc0f3018e04d47108201013a3c6c08d8005171504d67108201197234841798d008237001c28c851b19de451c08d8d5a81e7031c02b80cb1a8d031e323864f0c82031c28d83d7208d031e0798057017e032c0638c89036233642d185a90316116a079c0c700ae032c0648d0f017e32247f681b119b202f4323864f01e601d41f283d71ffa04d40c4830f19c904d602b80cb0192343c7f68cff196e001c1c985a90b3a10bc28c851b1a3a38841798b2715ee0e6458540f39fda33fc025813f196e001c28c851b0a3a0ef40798fef00ee3474710822304560bcc6768d4f1ffa046e2918b2681e7005405d40c7a3060f8402b80c9017e06c405e8c7d199a031c229848b0c3a338a063c0c7036202747f68e8b19c2335c0258cab07c202f400383930a32146c66f84af184e24146f08fef04461d3409d893280af015c63786470c9e146c320904707ae31ca02bcc5f01e63174074811b095e138c0038383075e06c463086470b46015c0f88c5b03121b1c277815e823731dc0d88c610236062c62d411b818a31c40d88c61230631ca079c1b118c205c463a4085809e08047f78e2080af015402b8084818f113c051c51b0a3a471204ec3e3039d0216042811a811b1cb408c40858e1e1da41d940318a32146c046400f87963cea003c00707ba001c1ef851b0a3e003c1038d5b041e07fc680400f800e14641e9809d0622031c0188c73010a001c6aa84211a8e033c80e813501e610248cc80a3198a003c68340a3800e3554210901d018e31cc04e8311006204d40798409010a351c06785190a3e01d40b58c9b0dbe1bb4051824903c209446774031806600d4018813718b904d609a819f1969031e0038d550a3214748df409d800e355404e85190a3a0eac2138c72813b021404d80071aaa108480e85191ab605046528d21013a0f4c6a1409d843202140638031000e012466386ef00621b7c37f85190a3e14748cc83ab00ea102404e87ed0012092408581e11aa5050604280c70062026c0038d550a3214741d583d3081205ac662807d013a1bbc0a08cc71a85050610c8d20826f318c8dc8c68826b01240238cfc81e704d4003409b825e348204bc2071f8e084a042c00702fe025c04d9199010a05bc59a4085807e46640428b34813705fc00383dd012e05a40b98171013603ca096c51b10ea04dc89c855d15a503ce025803f0c8e168c2d5851f0a3a05040168189031640f436380f31ab1025e0bf8097000e191c2d185a90b56193c6468421191205a40b9809b233204b463d833f17e6321c22f8185030e320c64786c706622f8421d8b4c82ff001c1ee8cda810b147c28e804b010a00b4326864f030605fc08141418096193432781f30306040a09bc51b235621d204dcf0b1f69025e0038141031e001c8cc83db0a3610dc7cc80970136147428c8061075602c40038137007e191c326864f0c8207cc0c390450206029c3e241f198de110463b418f8a3610dc7cc8cd7087a07c20a0c0070a32) (ReplayFast.packedGroup 6 0x3a742078d0d06521a64933406b8a86138c274815f09ca00fc08083b9076e1a0c2f792bb1f1e0f5c0a680770356271c2e78f8516e23e0c11e8241056a01ac01641ab89ca13a4087414d986a0a0c341807103f2152411584c10d963a9201fc30b007e05320a7c47f2341053608789c68117022c057410f86920d1455f8adf16e100fe0af85c304ee17bc7c28b7101ae16bc11e8241007d035e0fc8571172900fe34185ef257604041dc802d056a0edc01f80d723da27942a881aa81af11fc03b806b8c4a0c8c08782e0807f1a0c0a6815f04ee04041dc83b70bde01ac0fd8b950c36184401f8fcf03923e1455f834316e101ae341814d04ee04041dc85ef257601ac01680b908c211fc1488241014a053c81e406b81ae1a0c0a68baf02020edc2f792bb023e08840358076844302dc231414d8456087480b406b823e04041db86830bde4aec038806b029a170c227861f1ede088206bc15f04ee04041db86830bde4aec30c861d0c2a405c23081f9016e035c03b8f8516e20d0c0898abe84ef04041db86830bde4aec22b8277202e07ec0fc8435023e05360a6855b0349118e06f844b829a06920d5cbaf185a06ac61b4277975e15a4110cc2d186e15440d541018bde43d42a881010ad230dc6169253175e06ae7ed8bfe820343d42f791f703d230d408083f507ae119422d80b108ce1544231822f04ed04065ff8c35175e11bc08090f50bde47dc110855125521a0c95d8493035602dc213844b00ee15ac2fb444b986a383414184458d963a72213c3e3091906ae5d78c3504421194101843507c6047c716848d0caa03840d581a5069a0d8c0a1863916e104062f792a921ea1a0c95d84c5091e2ffc0808465040611141c783f507c6047c5d781a50bf64792080c5ef17fe123c87a91f703d21544058844b084e116c08085ad07ea48ac5d78b71046e17ec61a846f04ed17ee2a885690bef03e4616444b816e02c487a85ef23ee07a42a884670896118c1178277186a15a41858c2d01f22eba13bc2830bb209dc39e860088c7057c2d785cb08c5150e27484e5148902ae27080ab0c090c2e1fa8479207602e42f5845b07ae1704487815f07720edc34182b50bee271c7c28b7123be08f4016811f0bf6150c2b8830b00ee0c8c312c343157d17ee8ef847907ea17042f5861f0c4644a412a825721f20ea44ac45f7849240ec05c890f0bd60fd423c845b07720ad434183b707ae057c8ef8e5716e2091c0fd90170ae201dc1a1811d157e0c8c18545bd8d261e322c3c587098d16961ab8af88b0300dc01980648af70bcc2ca41f39a120b3c391870305c5005600a81f28ae700546284565802a2b6a2adc0150ae514f600a90b082b300540ac4537802a438a15ac015056912fe00a8fbc895b00548ee42b1802a0ac2255c0150f3d129600a8f6a82bb00540ae447b802a159222ec01517b5116600a904488a700548214445802a3ee2221c0150f8510d600a8fd288670054799442f802a3e02215c0151ef900b600a802c80ef005403b440f9ae23a5c2078e8c884f0e3c24f838d08b510862f0867509d61a9c7a88ece883717b40ff43fb8812296a029c03300a500d601a920e87cb009c7af43e18cae418a1efc4e916a10f7632c90a687af0fd423d43c58cba12aa183c657060d0b8e09282e2878703ac37e434186ce0d02089c66502250efe332909c877b19946c043bb8cca392a16fc66505bd0b8633282e0876716f496943ab8cae38221d3c693211d0dfe2de8d82867b196c19e431f8cce1172183c66b0d090b9e3328f7a85c703a408542738b36167c22f424f825e1a2a126c7f31d5a3da2108d055209a1f5a103c66505c5045e127811683c70ec415c418f80de01b42bf416f8a6e1dec22141378b6219bc7b941038cde4412079c5d70f0e1df4235908881931db43a28671062a3d3c17b855122fd01a62378067a0aa13943ce4065895a18b425240638b9a098413281bf03c500fe1dd90f1077e14f4230403d802a0134809403b804a0fec9039197086500e62cd85a704cd00be21e8f0c802f36dc77782731ced005600a8067031e01941968207063e0c1a00ac06300ce005414c85bf01923cdc80d82070d3a18fc8c681a100ca01a4261818f065a0924079803b007200bc01f886f10fa2044431816f1df2376c6c38db106360c741cb80bf23810056081801511d2081c01c803d1aea094471f4015807200f41308207019203cc0318015002e019c03485bf0bd2189409b8f370d422b642be9091083616bc1b38246820700e401e8261040e0194033818f10520cb40818816840f0324079806500c600e401e806700d21b240c7858105320cb41308207105209344098817104a0c64141855d1d05081e0c78207069221f2103c067019201a407986c90b02018c14c818f11d208441a48206842300e401e8e3d04a235ca0bfc2b3061d04d60e68e4c819304d4064882b0692063c44140c9826a03240af8063007200f403385cd24fa4a0414c860b1f0a063c45d83431105032609a806500ce24ec0648883065a040e18c8306819304d4064810282fb471c7d08584826f16fc2f48620826b0dfc09a8137031e05f209bc13500c6019c0bf8299007a3ecc4128349031e21e209ac37f00c6019c0bf829901e60b9c01e910f026a04dc7d9881f0692084209ac2e706fe443c07983610686))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c2184009825200220e2ce791bca0bcc72841318a9e47d40e28f7881e303c4098479f8cde19c43368b1685970b3c1658e388837359c1bc8d6880130bcc0044207855e081a0dec1bd0835032e06587ec8efb0fd490c477b8efa1dea133c7c30f3d097e2ce85ab04cd095e12b825f0b5d20462ce85ab04c9167e2cf90c48b37166c83f47fb8aba15645dc468f86262c02346c68d0c561a3a3ebc287050624fa3e6c3430506250a3e4c5f5250e157456547c5928e17fa3e1c37b06e23ac20c1c1831b760b246de47bb8b8a48b23d4c46d246d1e7e711836d1c391e76619907503c51e36003826118ce34541288ce685eb1d2c1418287128a01a44a542f187ea117a177c2ef1d6237bc1798e5e85df0bc46f682ef1bc50bc617882f51cb1034e27f80d28b431684876477d86f60df473e477b9c2a0de470e477982ae00b20c1c2cb03051dde237846d117d118e2318f268ed30dc476f43b9877247d23b2c37b1ad91d363a68dc885b30b640574755809e01da3a6ce7d1bce15ec72946038c063c741e58f008c070f441e48f0c8c03088c11482dc8b07180c2c186008e970a1c141894c8e930a1c14189528e7f0a1c14189448e4f04ac393472d8afe18f403b47298aba154c4ed4727824a3772392c1271b711c8e14382831029003e024800e8e430364360471f81ba123238ec5c120d917de2fd85f685ab199416a86528e2b096c937470b85fe4442382c90d0f76246a37ec49310051bde24981fa84d72c8c26a826b14951bce26a846f08da2e5a21fc4e921ca0c8a004c26f001110ee3e9843f08763682377c46909ce14143d787ad0eda3f14938868a89e3139c3ce84f08dd71a5411b85d91b321492374c22117c51b061ed848c8d5f0a1c4a446ad8b661e1c3ba8413134e17e234fd0d50d5118de349846f07da17fc3ed8fc50c6e0ca2344c6c9246100060228709016a000436846858cb21ea233ec50504ee141a333ca1709da3d9a31cc2a1054a29ca319c63309d213b44df4633939e13944e3461f96e213945bd461b809a013c18242bd8f56141a0e0c2bd24b20e940e046158bb2175c2e98a308c23125424989b08bf713a42768ab88bef2b242728abe8be719f44f8425184a2148c0f14531a1fa11bc2368b38899f2adc1a18b6488c7140c78a41c1838214c217bcbe1201d0af6014802b05790b06576829f150d078e4da81e313ae0bdc1a68463139207e44cd849309d205343d284c70b261a4494c8965011a2754404866b0581118e231898b10420562231c4cf0b7e078c4eb89d50cd6253c2f189b5068625940f189d7253210744cd84df08c5133e0f1894f13a60a4c14186cb0ead0bde267899b2532259417b83431cae262a267c9d5136a078c4eb81f11352133c4e484df138212e427684fb1e3d133e0f189d70cd634a42f1894e88c734a44e442f792f2078c4eb82f712f2118c4b281e313ae0d5c4108159139206ac4da4463a5a2078c4eb82f793160d844ea41e385ee118c4c5894f0d92274c4ea84cf12ca0d9c0f181d113a249b47d88978899f118c5a7898a88c7275426782f708c627442f688010bee25e2267c9d503c70bdc35986b709c613f427f89c1139226a427887a10db6078c4e8902d13690bde4a784cf09fe26a44e085f312f227542fd898b0c2207f417b89d08c23133c27f89a9138217cc4bc861103fa2742308c5f312f2133c4e0867d09fa272433f85ed0f4e153c2a883af13aa0c5c15c914f0d190bde2f9897906aa133c0f489d50ce20c5c2fd898b054a13f417b89c113921d243a584950f361fec845868c8bf717cc4bc8355062e0d9c7d38eb713a2430486445f386d2253c34085fb0d021b042d3894f06a217cc4c544cf899e262c30889790bee2752308c9d5212227443408e63129e274c2bb82930ab20a0c75744cf813e274c1b384ce88c7275436489d30ab218443ee846313360d0c94c89648c231db408d89b48bf740644e98293121117de26889b48b17195c3ae876d0a4e1a240e5831105bd15ae4f0846f1345159e2d9846f0c05150e249852b8732414488344c18d3e1a84322910a83eb3f2c7ce40118a6a159c3e687650dd20ed400881f480e701cc85c44638b6611bc7b241918542064222bc5690a55113e89f8acf0cc2303a03ec07d0291112e114822504c111162df85e90d92187a207c00b05be0abc7ce43238cd613a435341f189de07c2185c33f0c1e193c15d8536856b137c8564277819e1a2c343824f213508862c7858b216d052e077814a83f70534274908483f305342748d22811b13a40a686ab0d5a1e9487f400b85560b7a004c20b0eaa1be40598009001602320d5c677029a1e9427486910926131c2c785930d5e3674403414d89d2203488086ad0d5619d42f18a42821f176c95541018e2a1bda01fc03f0202138c2f688008203138c01f84e7231213144008a330bd22fbc0488bd0807f00fc27284e9186100fe01f8be0817b17345e3406b8bce16fc2d7403f8a8613a427384e509c600fc035810f175e30d423785b30a4a1f6c3b892ad01320fb420983930506176408083b9076e1a0c2f792bb0d26271c05e848d029a07e42a4822b088902f64e38baf186a11bc2d985250fb61dc49568099017a02dc0d58d8f0d9636a4043cce900f6021a0d5c5cd04ca02dc2d6823d0482118401680e1023e112a0a6c48d0532) (ReplayFast.packedGroup 6 0x3f840cc9116885f29845684309861e0c248d7842e90970d645dd8fa32029205628985df0b791f7e3ef8a6b062e2b1a393c6750e4d0a7e0f78355053e0c4c3a3481186aa177c79a47df86321f7a393c6770e4d200e5898bf909a2308a3f6cc0706c22c1a3efcac706262c8a358c7a5101a1ac23c9c345136d1c9628987248ecb292411587a68ea708dc1a887ec8c4b2e6c2688af08adf15bc312474386b24562393c66b16351c5e3358ffa8e131cbc5b9464d902a30ea064c29f019117e63c985f881e716cc079416f876205ba2c1c4670b0518961db90f488930c4c14f83550e85057632686470c9e057495943c3889249d2095c12b0e4e36fa019c033216a0f0a008c20f00210b5640882d504c101c603a80710c491bc63278b8b21cd045e74c8e051afe375c08b8ebe88c7118c71943db87b6424a33ec3db24ad045e1e186f1022d189621790f08c1316fc350414b8c3a3832061c37d0ec9000e0a591732295000638480010da21be4001912280c7464c21280628013030c70b8d8b1c3e37740048e0e8a7b01bc95143f787ee212a066c26f1b5d030e06180cd01823652061ce170186362a0f9cdf11cc237440f98e44867f2c742688c36848b0f6c1ea8390839f02a40724191843e24a207bca970aaa2a4a03fcf9101ee01fc7ae85cd02a205ec42a8e2e80ff03dc0c885bf0d421b54322841d065e464c0a88f5b222a05e40bd833f1f3e169c2d6824500fe120c0d2860901ba11e405d407f8a02073c21b807e839f14040d08479170a1c720c8c53d01ef464c0e781910c4a2dec30f8b8316ca3c7c7178c4d0a020dec1b88b491e463b0c77185cb01ee3d72312d2910322189433e8b5914f62dbc369c4930632200a33ec1910c4a461433a867d0daa19547178859131e0d24542467d892a19d434890ad0caa19f43748e2f170e21643c48a85058a444a33ec67514f22d8c79f87ef1e723a4c507462596ce4a4453e867516f23cfc3f78f390da5064694881910c4a064433e84e51e3e38bc1a1834506fa0dec1b8896d1d3e3b0c77190ad0452066460981788cfb0d0c1a28ac9084a273a0c8d1930322172c3518f5d0c7e1954332867d0ea61c5c1a1834512c11c5e1a9814d0f4a1c5c5f5834312ae2a723a9c353029a1e6c3c884e90cea1aac404876d06861d4c3ef85c9218d1d4e5578ab505724a5c1d785510aaa45ac558467d90e20d4c33a84ed0d5620243b6867d06862b1c560929722fa1554561467d955a3cfc60341918cfa4a440c845c98b2a444a0c8c35323261724274814d0f4a064443787f313620d1c555419186a605343d284e90cea125482a86ab10121d4c0c8834512b51726435913f0b9119f61a99193215a10942e686551eba17d42e484e9029a1e9433e87f320aa1c5e1a18aaa8cfb0d4c1a18a8b0cfa2a5a2e4c7170b9221c61a18ab88b930d4c33a84ed0d5620243b18343155a1724560486f86862a320c8c69503211d4e3a98a9090d72b043a9c34703c5073e8c981cf0ea62dc44348b6517062d245ba839916ae3bcc64b8c928ea721a40e7875323260d140a989c703c6268c4de8f9516ea26ba3a9d193215a190c649886b16e22d945c18b5716ea1d4c5a4486ba15a190c21291930ea6324c1a18abf15a22aa454c8b75156d073e434886b23261b5432186550cca324c0e7486b90d21b5432186550cca324c435886e89af054c26b41cf90e22d2c59e8b6916b22dbc0e78faf238d21c64388a77084229d2438c4ed0cea21c42108b5510b238ba438c675168e2ce45be8f3e90df0d0c5468abd03e22a72435c4ed06a619d4355880d02b62024649834310d61d8c0a98179020a444a435c4ed0cea2a2c54d8ab508d22164285486982a63d52431c46f0ccd21761a4899090b30dec1b88bc30d15215e0a992c8890738bc78f85031e1d1206241848100ed18263048856820308f4016407f9d4e3c8c42b88551c0636346ef8e29018a01fc8a580ef0201215e309885690ab0df442a80db1d3d215e06e808a90ab0df41bd8e9f1fea3b0a417c609105d213e5928fe716f5212e5e4846917e9210e8ce8bbc906b37ac2ca8dcc8dd313a424986e8905f184c2d745718bce15c42a3467d89d2124c3358b870fde122432c814d03f2056c42c88550cf920ae13b850490530c5c18c8a64904b012c02882029043124c7e1481f8a621412147c3ed23c50a36146828f00ed1f2e3d28bea8b4b19dc2d247258d2219cc8388fc08da73a4c509463b89263f242c24639970e1eaa218c3570355029e05384308af315e462586d309850fde237846d1731029e1fb929c8077029c01d4573831215ca102d0c104090b0631c82c0829f17ac0a7408f811e3e22095c12b0e4914b62df852c80d7146c035421b8bd6494a0dec21b03790d0627e8340851718ec14545338a661f2a2eec1dd171105be2ee816e8e6f0d5439b44bf8b5a12fa07cc49301f1052e03f814a902f0d641a98a0a8ff73ffc2768c188fcb1fec3f2481586c22c7a157c283050e252a102d04b040a0abc16f474f8e9e17fa3fac5b10b6a078a3f2c7e517791fae75387eb015d1f4e2118484887710ec3fa87d28e531ca40f148138562439a297c46d08e249020eac1d5093d00be0178f1c859710a42e5907708620fdc1d442c98596371c1648dc088b31904327864d08b1096e12d852e8fdb0a0c8e147c387ea)) (q (ReplayFast.packedGroup 6 0xdfa138c3db20b109a64e69231158d099651e8a1d09a2282212fcb831fce2cb2000c0010c0d04ce000813284af00041dc42558002095a128c001105d03f600080fc81170004045424b80020952116c0010a6d08a60008e36812b000404a42278002477a112c001077d0886000845481ff000407f421780020b42106c00105f5080600082d281f7000407d41e180020b9a0e0c0010775062e000841e82bf000418640f5800203d20aec0011f0904e600085ae825b0004329412789ea19ea073c80316cd039600087e081b7213c62440d190b238c2059c4bb20c902763af878881371ac4457409780da1d92043c5e3109502161e1820280e308b4038407d817e021a006c5d9001901e6335868e80ab106433e40478c6a0a2a022c4730a5d010e32281c0806716cc31b4015802a2f8a018c3490f9900562c68220802319742a1400d86a23eaa003c65d0a5500161e58010800312e46aa800100ba01842618001001a017c28f8519000a078402e805b00c2138416c8d5b000e146412f8c72800314642ce851b0c82000400a803102ea05c4002869d171632a40238043000a094400385190a0610aa018c01502e200540188175010900c600a80010b3a1904134869d006246ca00ac0010c8e168c28c859d0a36190400a8033000a2e2c0b984df02d21a7437880451952203c2b986c70bee0942022c4431fda12ec2b9856308f500ce00a80010c9e146428d800502e600cc03c878d21ce092c12881e309c2137c022880f12d6259c4ad85e512bd011600285a3064e20043194033802a05cc32080050002191c32785190a36147c2bb822712424634873857302ba15940af845906e5005600a8033000216743208005008a33c40198001000a036c8d990cd0521011628c851f225a011432790e700aa203c096855719c1015628c851f225a193c8738f62808b3f7c04e91b2806716ac28c859d006601141328079120901165e08033008a001403c40458b56167413185a300660114311842301ba193c87380010a3646bc3f58160808b16ac2ce82630002168c2d480451ad6108c3e983d51d4e1192022c64f21ce000470d91b28067146428f8033000a089a019cbc10c9e247a000c00100662774021c61d000a138436b4033806605cc0b88169031500ce00080051716193c04b82df0a3614642ce86410d3a32a40038393050a00cc0ba816b1f3e011c7108201041a01141b68055000e00dc09386d10e260684229804306f6039c1a28cbf00fa31a2019c001000a025c28d85190b3a190434e8ca909c2001c1c982850a3e463c0198015802a05da019c20d02da3a9c63f84b9013634846528cc519160dec01980c519b1025e00280010452025c0ba816b02723bb4088912108a5025e000800504521bc48d88290800300040ba8171012e02160428bc0812f00042ce86410d3a05c40ba84df0a32146c2bb803102522f0428f851d234e025c0888501017200b204bc51b0a3215dc2d185a9027208b40728500810b14648dc890480f3193c28c851f122e0792000c4b9000205a40b9818a80032f044908079010a193c002822521ce138428c8327236246bc24391e1086e00040b6890480032294458837705d20bfc17e8055042e00042088c7c80f3193c0028d5f1242089487384e1116203442ce85a30c4623ec1128007006e146c28f91b10f3a467c75380af00f2495404b8c7f0da21bd46968c8b0166327c1388cf692430014490437799b634441bb8d2c8f3b16742d58265000e0e4c28c878d06fa1e72490c64f0a32147c113891fa1ce469a48bc22505c124261a28a7c88b317dc31983472309094600385191ac631dc1288cf286e7344c69283731a5d062e323818b030e1162021c007006e015409386df0dda010c1bd8c688a1f1874149420d841a08641078cf8841b349c1068d0486db2e4c669836d19a1092e125850e920b1e341be804684bf0944677404784be001c28c8046882306c4000837d1901010e00391d10822330a000c043000e00dc36886f5000244ba112c0070726167428f822521c103460d88cd901a23332452c8a5000d026e04d8cda91f7001c1e68d469163326c66d442b98e2353c1288cec808f3324630825119c1011602380451959106e030805b091901fe25c807e825316fc86540c38186106a072cc3f01ca10ac93a4127824e33440948caa824f049c0978cb090d71bf450d4817902e28a41a88b488ec310f443546078c0e1d82103d163040e091a34dcf530d3505862118160914b0f1c6a1445f8b36167c22f48938cd63cac345468f8ce2224a136d2490fbe1a3c1368870905319ac33b8828912719b459947498e921352438c89311622ad2414c67316611a3e45288290d1d0f464388ac6879f0f4478983cf1de10f461e683d11ded23a61d0842c8e870d4c3a148bb943228e42688a04916f15642ae8a4e8faf1f5c95848b1862e299a457ca69062e2af23d4c7a921d122ae8d484d4914b20a45534133826603f244ecbb308d22f92449c31306322c3a358c31306322c6a33dc6b117d50a7e33d85df053d220e1938eca90fb017c02e832d0c3521e623787c490eb19e409d47c58f8a142215ecb87057921c65568a7d09a229aa252c46d09e110ce8469296877318f48c485f109fe0ffc2d78241047a10cc1dc84a490df0d9c88d864b214121ae1e48ff890ab) (ReplayFast.packedGroup 6 0x52c240414994821c442338604828f0d0c4b1411b88ca1c8422d410d86ce1e5a077d11b06ce192c91c40eb8ad2405c19c90f881ab0dec6c940478a0a1ec43d687871f8a161c2924037835212e42fa84df008a00dc5d28ba3173a13942528b8f09fe03547188169008e381a06ac37d06f63a84762918923dd011e2f884e5092a19bc0d681710a0e37643d787ad01d61b6c7e282b90966131c1d7812507d211940868b5f01aa1b0477a40378bea06a401b84df176a03bc2728045179612e427f8f270d2e1a6402340ef8de621fc5cb404789fe462457d8047064e2a5c1898ec4808f462457d84ff0bea2d3c5a3834f068a3b944d086b5144e0a0c7508e0d23de03f47628dfb05e639bc5f88f8b078500de2fa84df008a06a401b84e309ca2edc048809e806f06a425c85f509be011401b8047176e2bcc04890bd14462cfc1a18283151e3a949188292808f19643378491008e1e5436d87851f8a1e2c3d787ef0992131c8b383dd0a0e14147a08103049e0fc4075810b08e20e72023c0830f5a1fc402340838cde431c349865909223f143c58083098e0f2c15085930fcd011e28284710a0e06bc33790c712461a4c32c84911e824a0c08d83cb0b2a1e2441086d90b260fc426486e701de011a041c4911f8a1e2c26484c722ce020c07792b70dc500de32c866f092213444b8927b006e1fc43f787f91f8a1e2c3c2815b22ce12d48638f6d0a0a03a41c181470d26132426382a72509051e2fa8bb7061a02440a2c4ff013d03de5a288d302b22eca05ec6cb1ee101160d48053084617d402286a50d9612e477484ed1e4e063442a8e3305260df47524053808a0cbc21181a90cea014c05e84df09da1aac4048807101a1b6c7e2815b0a0e14140d88145173a2e8c24a8ed301ee0f2415c4145808a06a42118053017a13b433a86ab101a056c28381b10a0a201c7e288090eda1b6c26f832f0922431c7b683c901ee395c17d40f789da13244d287b901de11d41f9902b0efd02f62df86750d46107432186450caa3cbc27686ab10121db405e80f7151e3d045da40f78cea13b435588090ec6125485286f7094e06b43ac40bd95163d045d14053865e234c0ac8bb30cea13cc355880d02b6201c7e288090db6125426489a5098e2e841f990a5218e3db428281b101de0f240a484750ed61c62022c42b01ee01140f58053084606a433a84ed0d562024406876d02b6141c0d881af017a2e749508bb4817b13b433a86ab101a056c28288071f8a202436d86a5092a13244d28ed30f7212d42588147028a0fc41e484750f061d6c38683b5023216240f68fe711aa1b3a029c0f7057e108c0d4855100a6084c05e872f0cea13b485286ab1012203422a876d02b62ef45d888cf119a114c28240bd8922199415f8675017a16fc27690a50d56202440684550ec61b6c3b6815b096a141422c8685068a268222cc675177a2ec446684538cb2269413b421381ee07ae80084df083a16fc05ec345133d014e07b805309be10742df8ba080a7154407b81a900a60d144ca40538cea1cbc46088c3173a2e7c24a84f3170e2e8c4d287ab0fde141c32b882a808b10ac07b86a50bea084c0228345017a2652022c1a90922154433a84230bfa201c7e288090db6202c7d280f7057e1a942768f6d096a0d1476680530e5e199c8528455035e2ec451288cd0f720fc4022800c80a706a433a84ed0bfa202436d90c7100e3f143b1880b1f4a266424486f7028e05143dc83f10cce429422a8473035e078c82c894507261d4c0068065016a3d5c0f580530df1084e0d48675084617f4404876d10161e1c21580f70426114c4ca92a11341114e229923088ab202436d84ed0cea431c2488763100e1a44288865d0fce0a942e444538d4a48ba07bc42303520d0c07b8a9508a62a5a022c20f0a6a0112229c6750bfa20243b6845308aa15748c98a9088ab4a8454540f7868606a421184ed152e440440486db06c2298c2df86751516107c86390d701ee2a4433185950951114e54b83610cea137c5458a8f0cb205343c8879b079510ae0d4867514162d1c74988090eda10ac79f8a748857282c0d48675168e3a4c404876d0db61d8c35282bf0cca1b5459d84df0cb24ad41e58b3e88471a941ab8359102e395c4fc41a983522ebc211866514422eb436a866b09be3a4c5d38b9b101213a424986fd0cb21d8c8bb8311094e2bc4082841688472a342118baf035306a45104423975a0c644638343167a05645d386fd17350db624982bd89d20af20d4c36d175617641418bad0856108c5d68f71217a2ea457885b10cae15740d4442b88562eb21b6c6c913d22eb4578835506da2eb457883170d9245c419383671d6d108e211842b88562cf2211c6c90682108a215c343151a0d144cb923120021a24211c0911735107e335906f220110662f38569244110462f18892881f14442ae859887b7109444143cb89ca12548638595094d0c3644e846f08da2e42050c0a106190f0e825840e877f175c3e843bb8632224a1dcc3b92272295c2ae8a588773294c45b8a50861b1d0c1864101848204021bbc34913450dce332914886db189459e415d8b860572186ca09069e287217fc22f0b4e16b47eb91c285f72e9c57992b517690b9e4ff922514950b663f68b5a85a71d2c95742d18b6616ec4f0428b85061aba142c6630d06))) (q (q (ReplayFast.packedGroup 6 0x3b9a038c4e100e200c425c9189062e4a641938ec280e313fc2f880710e7605144c783430171051694c80938692008a038c0710cfe024c4ed40b9a532008a049c0ef068a0e02038c0ef2532008c0388343131d01c62f89299004603bc2e583f5027208bc0188287053e0d1450d4031a31210b4038803114de03bc049403181de13fc2168089028a462401880b8837f0b4c034873e82f739fc72a8de91b960c642bd407180e200c421684ff23122d3c044809f017302e40bd81bf15d6281c11b85d9050600cc2728b1a837f02440348b0482f72bec0488aee824304842d885b315e9048605c817b01222bac5038afb02422caa0bdc9fb15c22bbc58481218a220cd205ccb2301222c1a038c4ff00e2022626f885680e346242168b0d09fe135450286651642024487d8b19052625ec25c81be80634a6421680310172022427089ab09fe46242f885cb09721a8c8c9863f0e7601c205cc4e109fe0f5485680ad0ffa18fc3628c99012f06240ca817a811310b48c4832714de022495c809386862ba2044c4d506322814149897b04fe493a038c08900e22b8c1a18a6a81132cc4538897d215e2caa038c293064e01c404d831909ca1f5c75040718aee39fc0f58ec6806310b42f884ff07ae025c33f9189006237e48fa863d0b96022412b85cb07ea04e40808121064e024c25c807101720a0c73f82970fbd04862ee81e0817327f427289fe80e312e41eb8ea1017201c41bc8ec481730edc2e583f502720f5c49480770a92171c949409389722c846ae8b188113462427f842d0ee60d9c25c8031069a17c42e583f50272102421b8293048e02e40498089207247f42338121140a2c8458c897b037f09fc8994121897204844a0897512ee0a0c899412189720a1c09089fd226627fa090c5b5050e12e42ec85250fb21cd413d915d1add00c621684ff21221dcc1b3867f0be2172c1fa8139231200ac01381c3047a06fc12a81c70a92153c1ec80310cc604b44d581d4806319fc09084b924164a4c94c803109aa050453741218d2e136c24f812c8063048494c84e1022a00c43eb8834806300c4164442d89fe0bea215d27f2165108e85482de85f30fd417c43db89ca3c7a04bc09705310ac633282b102590f56056877c84ab0a4c125825522f50f0e0258051104a1b1420d433588de0fb437542f98b9e04e20b1c16309ca2dda14bc4e50135030603e8752800717641528351046e11bc93587dd0fb61f643f187451e9a1cd40ad833522761434060837b00060be20b3ce2502ce35ea046c5b3052d008e01183c3158d008e0468023156a137c0a990770d363e5455e8acf07f22a9c5ba8a96878702340118ab507462a141e1896b251a13847b8869d152e2b3c31f817d154e201456e835303f10f0e1d1834515090e8e4f983a315ba0d6456e808d110205648208ac7156a07e454b43a3811a043214bc5d9050621e2046c08d12d60a5c5428feb069a22040008a9707860e8c1ea8ac687872b74046896b052e4ae4542408d8786135404686c915b902360468a97052e2a141d18ac7156a07e41ab8e5a811b02341ed8adc811b02347d283c309aa0a5c54283a3158e2ad424989f302a2395c27090990bc60d6480a860f14e2464c31f81ef15aa41ec1e985a50e3a2a9a046c3db011a2b721edc3c30d921352046c80b07462b1c7d4808c878717d43658297150a0e8c56389f304621764140836702a20cec55e864509ca00cc84c8a96852f0e8c5638297152e0f0c26a86c915ba0d4c1eac1f915690f0e14b8a970b6611bc1ea83c30f450f5614b8a9707462b1c1f687b915790f0e3c3852513e5074e27487a31016074c2634297956a13841d18ac7068a25ac14b8add0d960d4c4ab814d0f962a9a14bc34512d613848c98acf052e14441d18ac70d9213542d883c3154e0fbc23686eb13e50f0e2709193159e16c405684ff23121f0c1ed89f308ce0dec1bc85d90f890a5e14b83a38046220426f8159150a0f0c3648add06a6054c55e8f950cea13b455386ab1e7221a454b83a30d450f0e36583c313562a5a1e1c4df02a613f455e8f9516862a9a1d1c76f0cc62b3c8e38ab487430a1c1cec2930ead08b62df822c85771bec6d8426d85321d5a007c219001d0006000822382a2183a107cec50a063af20abc37b1d9100060008049857605548334001815a08fc8aa84bf087214fc68182230b9e01247a39067069a1914159839d0bd2182c1d1855b064e05dc00091cd24923b22024c0ad047e455425f84390a7e340c11185cf0091048e3a08a72809305540ab839d005a18344744001897e02b411f9155087214fc68182230956173c20482490ffe3e5c32282bb073a089c30685e70746182c000842d051a3e6409183271052180c1368ed51d763b046bc8e5d041e0124065439d897e383414c811501be45e40bb83a10ef10c362ec85590bf2442217dd29502510a862df86c9217d093e0f7827f04621d1a126c7f30f421d8c5b582cf0789084e46f8901123a093449541ed895e37f20f5c2870e51022e0458176829708741e1414987aa07620a3c3530b9613840a58147232602b494683431582052456286190c2e486a0a5c66b0d4a3f9c1a985cb09c2051c8c980ad215a4a3431f834310da29ac5608aad02922b144c98a9f13de17845dd823709de202c20f8fa50aaa2b0c06b902900c6) (ReplayFast.packedGroup 6 0x140493a83e902f6060c35580451012201c3b68fc5250623c482a88f283070134480891d0cb220842ca8df082f705ec0c188bd06a221220c1c6fd06b220f20bdc91d115a0d7c41f416f8d9202bc05086c9015e16fc2718051009e058c94c841d09be14042f5816f0cd2153c3cf416f82de3f9c45e88a9115a39cc450416f913e22344478e73111102be0578051009614047f185ad24e902be26f90aa801302540a086c909c60d3400480af1cae058e0b1890110ce223432d917682c7058c33586ab10121db40df928282c70d2c44f40af869a16fc271805d009e007400f805f00c2199494c841d055a0e9472b832b06e60b84082816b2426484487091510aa201e405790df083e1ce4498889f1092204441640af920223e4446869f107900261a6809502821b242df84e300a2006c00f804b0012199494c841d09be127c280927507d205bc1b58131055608341708105015e49dc0bd88f311e212540b1417b80ba016c02f80610cb2208448888cb0bca2452057c01f00c20e9400e805f21c2154405786591042107c48e416f86d61994106800a82c7240447b88c511f222a4479865707da176c3928333087d02be48088c511f222a440e828f11e500260a080950d92006c02e811506d604c402f832d069a0184261818d033205e40bb84e1015e013c025804d00120df40bd40af803e018404a8141074a016c00c80af00be0174196801b022a1b2427186190e2a096c0b7865b0306058c1a188bc82df21dc442885b10ce40cc4394141812a05bc365814100ba016c02f80610e5a007c1d2905909fa076404888c500d223c20ecc05d00b6017c030891111e60b1c465416f8b9613840a086fb2326017c02d8061014e02b414d87231d3d050602e805b00be0184365863d0e5a24b4261816f09c24a64196814110f505be469801f00c223f41d285e520b2249209dc13b02dd071e3ec926a838716cc028804b0eea1e1c20a926b013209f422f416f812a1b2c028804b0d6e13540b7846d08de23b417888d682df135431e892f09c613f427f891b121a23b4108867907de235c0b784e10aa6464c493413b812a138c028804f0d9224f4348813b125e04c42a585691136249c33b84bd121a20243b188ff20b6124402282cd017104ee364893d012a138c3398fc110121b6c0e188ed11fe04ec48641c38d9224f42ed867300a2012c361927511ae0ffc48d8d2911fd06fe18c83171099058e3358858812b012c0288203009e058c0df86c9127a23bc0e181c70c3202540ec81eb1cd23694137884883d7070c49e805d0096017c234843d11be4a64442832d0632366a0ecc04b00a2080c47781c3127a017402f8efd08d2237c94c8885065a0c6475c41c78096014410188ef0386013c2a58931038e155449581d91dfa11a42e388de83b3013c02585351b2210f473441c780a2012c7848db3087a3c620dfc04b00a2080c02e805b009a017c03081bf11de23ac31e872d11ce23b42ac81c70df6238c0f68f04838f012c028820311da23ac31e88e70ab2017402d805f00c21cb402785330eee4a64430832d06323b420e1c4eb121d06fe36581bf00ba0184028804b098636b20dfc05d00b6017c030872d09d6070c485890d08da15640df41c38c7a241a0dfc05100963bfc2208da682c71a9402580510406058c36588e100ba01440278061098623b4335865911c613b47378f0322ee222c09888e71f8214d486c416380a2017403084c3009613bc6d6409580a2012c04a8e908263014402785e723ed04b62fa805b00be0a0c13640ef9e3e137c2708c2517fe06a462687f3185a1e8436c87ab0cc617142838c3706f6244a070c5d71f5903762738fdc812b365c21e8e9880870a4c52e875680570c5c1898022805300c427f804305f6135418b829301ba4624014877306ce00ac1a2809480572db40b18e8119ea3a82014c4ff05f60a4c06e8757006213fc02182fb09aa0c5c06e802906ce00ac1a2808901222d82015c951131a0d6c4ec402989fe0bec149804309aa0374018808901de02445b0834f068a3a244e184e51395009600f8025005200ac123822c81bb10b40218031231203bc26a88bb04fe263404ac4d1137101c633f8130808717d427f80dd0be2010c04a9181052612e403882f5006e11bc74a40dd89fe17c40218095230217d414984b900e23a7c0df82ae812b010c0e1877309fe12e40c4848309fe070c84885f50d2e1dcc0ca818900e23a9c02182930cfe4624044803702ee11bc07a81d504021dea021c5f5038601c40a480d909fe17d48c48071038605247b080e100de01cc3b983670c7a19fc2f881c70a7a198c2e280fd034a025407f80dd011205ac0ea812d008612b4103813881bb17d427f8071038605240e3853d01c2462433f80730cc603f40d280dd052612e421b8e9f055e054c16980690c61071e27f85f5231201c40e19091029201b433f84b90be215240ec8929088e151434c85f5052602240e34149891a109c0a441c3897213fc04481c30bea0a4c0e3ce9f055e0f6c16941c380e213fc0189189011203bc01b809f08de16cc2fa81c3038e0c341c080910f25071e2fa809112920d1450741c38bea0a4c25c87490386292c8998a42838717d43a4846f0b6617642ff87db0fb23f1439a835504d641545b783451389046e3fe811a828b15dc1dc8ea306de)) (q (ReplayFast.packedGroup 6 0x6ac48d4041911a2224447805903f1006e025802f0082006c426804d110e44541a4881a809b01041a1884c8037013c00b804b0d4a006c197836a8037013c00d805d008204540178017001201444299115103205e4260818d009a20c4287833710d90146189804b00be017402083250df63b0a027c02f0096013c02f805d00820c947ad8051010a214c1898eb4810b014400b804106c201ee1a1802280a300bc7ad8041009621341a18886809f005c1a6835706a63d6c443404d80b601848fe92c9090d012e004804f002e395c025838106a60134020929909be23e446881f912290136004804f0096395c1c0834310ed012e00b800908ce176c339804b0082137c0288f670d4d012e00b802f0096013403d81a3034a0d34271810f101a056c025802f009a0694271925b001101ee72b887d031a0d340d680170bb60024233805b00c20214243912500f613a488c4085811201ec00b84e90012119c88c407b90da0d0c456405189da13a4481404f80b60144027806123ee04c403d408180aa094203dc5ef091501661ac8832808300248ff9299083a184c20d402f805e138c00b8041097a3f040a981430d4a00242338051009e140422885050f5a3f1402c858f099624548fb888e80b31a9c3358704808300bc271800908ce3d9a017c02f035a05940b4804103020144025804d02ce374c7758df31db2367c03d80bf01d2049425784411f0e02d2020c01702a21a941ac81be805f491c1a681530286005c02e8061098600bc479891b120619ac32c84ed01a100be37b81fb092a23c200cc4ed1205005e00c8017001200bc49886cb00a2013c30b854a805f006449e80170012017402586cb0c3a185c25088490bbe00bc49585550a720334751402f803e018482c85c70749006600b86c900b60024030848b09fe0f0a00bc01900b60024030802f090e005c26e81610c7a119c02e84c30082016447884f111c1016602d800900c2121c204804b0576119c43f915d1b0d01060288915120604fc472402f885a005c004805b00c213842464019803224740048467005e138446f890107da3dc44959081121d00be00e805f251a47fc83b882d03be221449581cd1c9d006626f80178df63c8a004c0090082005c00c812d109201640048041002e00642ea812d00b6017c14c883f0eae1c8c0408839005e11bc1f6883b0386074a040c061015a138416540598012010400b8019025a016c02f8059053220e43ab90490e4501660048041002e0064096802f107613ec412402f805e09240048041002e00642d9812d00960aec02e8051009e017c21d81eb02f60fac23584e31aa23c0402c928f0aa214d4420854d10660bcc195813a80b3175434887db0fb20ca479c8081037245d47db8fc103ee0d4c395823a805f002402080170032016c02f829b0109006649c8019104a13ec7b884e3123223f449286fb1e46313427080528033014400d8019003a007c02584030876140400e805f09be4a348ff90770df6209c43d81df026a249200bc041001200bc00b805902de23aa02cc09f00b212e40c68ee880b312e423184ff012900be0048041005e005c028804b0576066431e80af125a22cc1b48059121502be2368a2a812b04b441d4059908a07f444c402f86ce02540178017015e0174027804d00be4b447f58059064a1c8c0e240af86ce025400b863d009e24b48648844812b00bc44c812d106500be34083650129005e027804d069a005c01780af06aa2264340817e815f00bc1a6863d00be01842bf80c506aa02ba062c0c7038221f2057c63d009e012c44d8141112d02163918756805f211c422816f107618f40178840802f005c05780c4802f021431e801b0032007400f805f00c215fc0db801702de100a00bc63d002e15640b788e6836f05bc41d4017869a013c025801682df13fc41241418ab2005a042c085018b20dc09688b2810b0214057c351108d021605780850c7a0314017c05f00c215fc01740c5925a4a347b888f909c2137c49181d8815f017c31e80610afe016c14a8085005e210441182810ead02161a88844805f01440258559005e0aea02cc05b00be3fac1484041828202142fa800900ba014402780410036007c025804d00c20aec2df90bf02de3dc408a90370752370c0578df51dc2399476d8dd51c8e3b5c06283c901d204940db820907061b9402c86df0ec21b34398840b0732103404083b51d0e24aa057c16f03da0d6441d81bf015e20920f6c84906aa0d4444f8e57117907ae02582bb00a201345738df6837f21241a9883683333b8421e8eda82df3dc40b74183846220520b7c05f00c218f42be8444810b002404280510096138c21d820300ba01440268061098637fc78384af11c50216004805f00c205bc04281830c7a11147b8857c83070504477417b80960aec028804f1cce10f4736408582de0024025805124ea0ffc04285510d86017c0308f71042618f42be416f801205bc0258051010a17ac139804f00be01847b8857d241a153a0b7c34d0012050447688e12202201c7e2860909c2137c45f87f311c90506004806100ba012c15d8051028210f42618f0682830174030855e82773b0421e8eba812b0acc81a400982760254271805d00a2012c03081410b7e1b242618009015e05bc174887d0c36031c15f9299083a0c4411484df0cd2) (ReplayFast.packedGroup 6 0x2164852834d06b23fac509413d813a12e405a85cd026200140738b791846319402f805308422f9a073c4e91e3e138402981f90fe60dc43e7400582620274053813d05ee02d425c800515020112002c353097207e4073800503e21084611413d86a602d404e84b90262029c21b812d00a607e4073800509da308c51f866b068619642f18e930bf6224c4049171055601647548c1e800b00146118a3f0cd6196450140059e4e3b9417484910cea4294355837b06fa20247628ea10db61db417e86190962490c73780051e49039e1a981f9065e12e407384ed06d63b9205ac09d0262029c2e684e30a0204b4029805f027604f41a981f9016a1c9c07386ab092220241a183d108aa193453081dd0e5e0b9c591852d0aa21a7c62040b586a6138c05a8a3f1496124433a83432202202422a8a61148d02d62718249016a0d0c406815b0a0e04fc134802318460aac22a8059187504fe271866b0cb2216209ec717027a2de432c8a1306b2178c818841f0776224c404855114fa3aa4384413d83f20db41ac837510d504ee00083ed026a2d6483c85e3141d017e0a8823f00bd04d6000922906a605341ef87a50a0e489c82a862d10b22ff2098c09d014e016c15a84df2002054c31f86430c8a01fc26981ad036a06cc2718187031a0c2405081310e4e428a098c32709724924759412d89c2255a053c6c91e6e1a2417d89e9031a0c9c25c81571c65027604e92b909aa029c25c8125246243ec820863f100a121478a853106861ea2092c091022b0ad426f815309fa190c26940a7813a4ae45b0834315664a64800800109aa02bc08a8bfb0972029c86184e51aae0fec6068bd30cae09d4018411589fe2fec5e9810f88d213c2053c0af09aa2fec27290550f421b6436d876d0f560ae47a08505075e2acc2338469216649dc5e9838709fe2d7a04ec9df09c2027405380af1836043c0a687a52186489a087c34d06a63fac5b040a7814e027408a89df09c2313408740a7813a135436592311ee22b343698c52813b029c04e80bd187102760538c47024a277c2708bb3000204546108675013a416a092c34d06a63fac5bb4115814e136462384e51869043e0228bc8814f137c4ef406380c645a42e380ad09c2173451780a680c702b42708e0100c645bc3024101815e0a2c2fa82930972138474f40d18bea0a2c1ce40cd815e17d43528b40818f0d145b140c58bea02f2057c051008a2e92028c0af00a22e8c5cd84b90bea03140638aef062e03348cf8ec509ca13ac0008089171d03365d180c715de0c5c06284b91d660d5450f40c5818e3d8402885f50976123419380c500a212e42fa873f00524a2c5c7846d1d29031e02885f5173612e48c48b8f090a11b42758f1109fa129400040c5806e1092057c051097217d404f84ff171e121409e408d8e7e0e72028cba100a201145d2808d15162e8c57783150d9213e2046c045174a2a2c364902706862cea028cba10542014c5d2400387da11bc356400180022d6c001808d136610940624003980e28dc0018c0900022d6c2f183510cd61744404876d09c2031c028913c811b00041a28b5a8003000404680d1181102360578aad180e0c640664001811a0004604408d980e28dc1ac86a5015e2ab418c808c815f395c5838b4f181228dc94c8c070d5220243b68051197902366048c07180a02f41838c0080070344000c08d180a28dc1418c0717f212e433780af086e00a4437803116b600040018b9c815f301451b8283015e2f3a046cc05146e040460384e30d7613fc5e78bf9097204dc6008663180a2f3c2369099173a121476e8371011904066038c05013e13fc5e78bf9097211b409b8f15180247e424240d1980e17a436489ed160e16fc25c83171d9242fc19340518cae30047b880510d95033633580cd10123a4c51b40cd8cb619ac86840c78cd63a4c406815b24ca2fe2028c6630b7e031c2ba8c070cb62ab485f86c90c323024066831f033e0e24603865b155a198c35180d116b60b641a282ab00a226ca068c2ad21ee089416f837302d60c0419d40cd818e15a460185bf180e196c55690bf0d9230242a881dd13660d145ad8e57160e1a7c51b40c78b7e031c33184b7019a300c8a8837f0d06412a066cc070cb62ab439789b30d9203341a28e5716b5033660485db180e18bc3158b0706ae0c5c1278a36818f42fc556865b180d000694c800116b603161a18aac817f0d8c7f540bb8176067422d40b58bc63f92057c46d09d63c448b48ea0812b17d41d0400980120ac2000c00900010216004810080ff002403f407780120a32030c0091025017e004830a80bb00242ad405b8012056202cc0090765014600482ec809f002422e404d8012110a025c009086900b6004802c8083002403b402f8316057c241402b8e023b9200fc5510e5e0ee200ec5d50e9d006e2d88f16803318e428240178fb214ea004c04b002e006c27084df008200241b088ff002e012c00d84e109be0104004835d06c201140fc891a8013005c025801b09c2137c004804108ce0d5c00c88c511e60f7c27485048033005c025801b09c2137c0208357003222840fc88ac8033002400d84e1083616fc00f8061074a012c017805b003a017c00c90bf055a484c1b98ca721c1006600b801b09c2012c26f804106ae1a94015804d02c61bf400c404d8746)))) (q (q (q (ReplayFast.packedGroup 6 0x2da031c4c5000a018c01b80af000a17d4946809100f5018e00285f500c613fc04b4047806600142fa804716c602bc50784e10b8e018c2ec828316ba41741ea404780ee00cc04084c5000a17d42e68493014e138c06084e1015a171c03192730972119c2268477008e41f48f483b91e41030626285f5168e024401b86a0814f00142fa809f012e02445a34097800a17d427080ad0b8e4264031863f0be20f5464c82f907a6025c8f54081800a17d44ef84e1169100ce03b800507da16cc053846f00662d9450e85250fb61dc4209839901022e0a019c005014e13142fa80c10192024445c88b5143600cc2728b6e819311bc2d98b631146229c53c8a0f0cb60c6429287dd0eda4a941c0803309c600fc0e88ae1069a0322019c5b308de14943ed8fc5050617641f680332022132c11a8239092e126400940c1813e138c05f806916b102fe237904e814f00142d9824908de029c2ec8283046e149401987db0fb2139c3b8873501824ab2053c005081201dc05380bf01b701a451a40bf800a02fc03d40c580061e8a05fc4c50bea248c04884d1058e3dc43d98a00814f297c0408a3d020a099203bc0a700ee02fc5bc8b63000a1a942fa80c5168e13844ef40c589d217541f687c703a6000c5c040bf80f601de03b80a789be001435285f513bd01de00285d50b9a01dc00080a70a2216c42ae8657019a443c05f880b0f7a1e1c2de8527257a085205fd09f230d029e03b86a501022d741a18aae80ef0014352808100ee092404e910f14260d4c1a18dab028e2a3a04ec8c916e50206062800480ef19ac2ea86a50bea1b2c37e8d2909d241047b890231085017e6d1807d1af901667c68a82807b083c70f4005813a029c098800500b200f402f81232532485406d82e518f201dc12f8493073231344b880be80ef2cdc62a8b8d0a22197415285f3186d017e01e8059014e173403b85e7010231e463281510c1e017c3ff915702ba192c0528407071641ea040c059014e0afc01e810f010231540738bcb18ca03ba073c0a70b9a05f45fb805f01dd0206053834b165a020457e8c4d017f139458e4081814e319409680e680ef029c15f9141007a0164040810f00ee319409680e701dd02065888c1d1822305c2aa9021147901de15f810f0d26124c05f834b165a2bf42f28b32807b016405385cd0cc6171c8c98f7100ee04fc01e81230102043e592834b189100f61249215216649dc39781dd040a0e7c30c857504c202841b591bb015205d467a803d03e50206040810e827f198c296904b22a1043e15f82c109261a4c077834b00f22ccc28987e881df0d0c5c64081857e492433084930d260544307805f03ea454404080bf966e297c2248c5681030d2c03c8afd0dde2c0a03bcf710b8e198c05385cd18f22c4460e80af02a208fc90a860f00be0c5c0fa8a3d064e048c5eb915108d2305c81081ef0aa23964040905880b3029c72b8059099e03bc09685cd014e395c05f810f00b201dc331813f06860c6448987a11692187c3f9413f81de04b40538e57017e043c02c8077050a029c0968a9909262b5c3368a610f4217dc3f941059452041452a4077899e01dc09dcb49016f0d0c54c4077820a453409f4059821e03bc09680bf1cae029c2e682bf22e20aac02c807716ca04fc5a44077827a0aac02c8113057e01dc5ff80af182228f433790550b6e08dc3d187a1102a1b6c2c58c1705721544341907280ef0ba405b80770ade04ec09fc65905d204141f68c2d0ff6415441087a10b2a1b6c93c413b8cb204fc5df40b78cb20ba405b813b008204142b7813f978a19b435e87f10fde06a43c58785079504ee05b86590bd60ba409d8c4f0cda3fcc23e86230aa21a1c3f887ef185a1fec041c785010504f619081db001502de05b847f036a073a09dc56f01ae01747f980b708fe073a087c0ef025a17ac05f8e57014e09240008b7b176e0d0c5e68ac90556044c02c8c3d0bca3f6c62185510d0615bc65180d700ee1d5423f8c3e81df02fc72b80a709720bdc28080ef1e4e043c94c84cf01ce04d65bd83431591043e337810f026a0d0c18c8b4916f61bbc5ab413595922aa454c8f49156d043e8a282ab00b2043c09a8be9173204145f64135826a2edc5df80dd07c21e8486b8bc4826b2dd47a48c3c821f00045eb810f015d04162f2803f1899039e32c929909c202b40738b5706862aa2073c87f24a218ea05fc0a7189202fc6248c1d17ee16143d086db09ce12e461b850110ea3c7c62b84e10d062f2c895817d18a902fe0538c1d1cae2e340968bcb186e13946268c551ee20d0c05f8022819707bc8a88c40816b124c348866b0cb2049c37e8b8706da0064374831106321e243f78375053a160425381f9020a09dc170885080a721642834005813a04c40538249016a001400084e900a60d4c0a6815b01ce02bc94c84e1015a171c84c807f0caa06b403d922906a61aac404876d09720d0c4328aaf0d161a1c6c2850b063a0c6c2b080ca81cf00042748134817f0aac02c40538262001405a809d01ce014c00084e9097204ec05f9215064e21c4762413b800213a409d40e7a5324264632812d14f21954507908702822d8a002c0b5013a12e409885cd000a039c09e8659027e011494c8c65025a29f4509908702830d641dd413f83e204fc5b3805f17b104fe32c866b09da) (ReplayFast.packedGroup 6 0x283200fca111436284c272801f13ce3d043f88fc500661fbc24a866f170e037450e80291419007e50986651422139450d9299141601a450c8129143a02d4507400d8cb219dc34886e905d61bf2005d1350001002632e85290945001603b85cd000a17d45e385cd00ee1074004864b0016076c70c90e702ea112a005c07700121a0432585cd083a42fc35986b500160b840b5817101e2069a005c5cd00ee42fc20e80090d0240046b080050bea4a64325837303ba04840058577006e11bc35a8f61097642ec14c848d007a007c04b804c8013002c03b85cd083a002410282ab027a00340de805902ea439a006c00b00ee17340048205027a3e34114900102720e3c01381fe8013002c2e68077083a40046b090bf253200142fa800d006a002424280610aee0084155813d0452325c1b4830f097200dc08f849f0c2a0e341f3805d007a007c37080390122138c77d80e306a200ac711403d8ed238aa01cc09724d640fc3f140218b9a00142fa8077001600340309299001200d480090bf00724a042cf81db004217d48cf84851c1a28bc8f784c300ba00f41bd8e2680434a040ed925f0bea15dc24284b91e6200841f3821700c500e603b92990b9a00142fa8009090a00d400690bf008e1ae401c40478b9a01dc85f8665083a40046b080050bea4a64005800d00c204840048485006a04e403780470d8e012c02f404784c2076c2fa8577009e467c039804700ea025c1418a2d1e3101d615f8de71d323a3c257851505e6372416b8e7c808f09840ed82bf00e6011c0b881692176045c3a682831459011e1308665008e1dec042838d042d01ce0c291430ef501be2e6813900ee00142fa92990016003403080090496383451781e124ba0eb404282df0ca20f041c840618cca1cbc0ee92330456098202fc07709724a6400285f5090a002c17780b308963d843978299028a0a0c026c3551d09012e09980f1032500e62fa80390b36076c7068a2f24ba018a004c5cd00ee17c402f92990392400400680090be21994940859f07fa012c04083bd01fe1b1c1b4804c801300142e68077083a4a642f880370b6600d4006800b217e04e400481d70be219942fa834d233e046c5af84610062066c8598195031215dc0238177010a0e3416a820104fa01bc00f85250e7a0bfa004c5f10b9a04e40028077083a4a642fa805f006e16cc21b8035001a002c33290011ac242fc03980090ca210ac0308075231217d42bb822f0cca03f4090832b05c205ac0b886bf0162075c1a6806f003e025c2ec85250e7a09e2037c4b91d8e39c41798dfc80c319442fa85f1208e13fc3834009800a01dc94c84b9001617d412481c10012091424691e51b1e063c7b080d90e5e030c03e8061012e36ba030c0d51b11017e120805e806b173403b841d253200d4002405f880204e2006c0770b9a107494c8005001a00d62378036801b002c00285f500ee00340ee8259236e072c2e6841d02da05cc05480990392400485f9299006a002c00285f50aee01dc2e69299012e0184242805f0be204e2030c37d1c55017e85f92990cca17d42428221009603ec35f40358bea15dc01a8e9b193a3a8a01ac5f5003e1b843f285d9012216cc93587dd0fb61d743b89107255a30ea006c5cd00ee10740ba80050bea00343008fbe801b173403b841d02ea439c15582dd19ea00142fa800b01664a6425d871f0e5e0eb41e78651014a01840f082bf0492479c8b28391001a1b1c0ba8173006e1c2c237812b009e00d471d80971c91013e73580971ca500d601a828903623852006c4bb09fe0f02005c5cd00ee107494c80050bea19fc2f6800b0f4e153c69883d92166482c8f88c1520c1002e2f6867f00ee40042e6841d253200142fa80a7212a002c2ee8f9d04c2087c7ea400b80ee173400285f52532400400581d1014e07a4271867f083a35841148f7f091e013c0d6817304c2072c01b846f0a121ec43d687bd1f4a3f148088001220e2dcc0068a46809f001400580770cfe08a425c848f25323dfc09e81130b9a17d48008665014e107485f8249015a01bc0a480b704c200dc02f817705ae013a02fc46f03a2138c2f6867f032e017c1f580f3017e1e8c2638000817f11bc06080bf1846420461d40c18bea024205bc0770b9a002c0e8841d217e05b40ba80d3082e0c0c35f40ad8cfe010483e80a9071a011c24f40a78cfe19945178e0d043a01047df80df008e029c1148f7f220641f2053d25d0295013616b84bb009a05da040c4ff080d002e2f6867f0b9a01dc20e9299000a17d4040800b0f4e153c1ec8d312166482c8f890608017002c05382df05ba052c328817505a9029e8f7819104c5002e17e800a8103173403b90bf000a17d48cf85ed0cfe20042ee404f80ee0ef42e6841d02e205d42f6867f253200142fa804f071a00dc83e854708de0f8c3bd407780ee4ae4040409d8f92008a04bc5f505060ee2040c07711b648bc0024077800a17d401980770102137c00080971ee2024404e40978066020426f8001000a025c04ec0a70045025e26f809d09c20b1c01b408180ee00cc002928d0102025c08a85f50122029e1a18b78812f020403b8023251a00142fa8124810301dc0198115000101de0198077000a17d44ef84df0269018e02e8266808f03d407f8176806700cc03b80050bea011c03189df09c2)) (q (ReplayFast.packedGroup 6 0x1fdc2f6867f01e626044d580851311009e01d806f00760d0c020810d000a00a401c802709c6027c02b4039930e00e45b6402780760afc1a180410632043400280291e821fbc3fc878502b601e483b803d05720ebc61491af1c36482c83e80271e5101e6270881e80830c6415f803b0d9217a44f684f880770d0c01d8319000a023c1a4804113121bf44c240418632001401d808f01061bf400e403b8076198c18c8005057e024402092830d1a19a43368551096e416419c8393012a02f472b80eb00f10256047865b06862dec1c0863b19462d5a020c08f06860102048c08f0122007404b40918fe202441c9878b0cb6133404a409786861fc404883930f16023c32d8b7b099a2d92048c03b0cc6001415f87bb0446024204ac2bf0696023c5928e5706862dea020c01d16c900ee04782bf007a0104004834b002e395c8a6402d807600b2047c05b000a023c048c34310b9023e1a1866b1e7e1fbc79c8e93004102260228b48810b248c4c2407d8cc641dc07586ca807b0d0c03e8005007a0d24041c01d139a0c6433592830fde3ce4749894c807b395c01e83270fbe00140a883670c1e3d6c79b82d30526079416481711c2500f6087803c81030014149401f86a60d6400f407d94fa0d240028988809f0eb48b0804e80ef0a4c169875680eb016c00e4073883a054c82f407186922422037c4fd02a60972036c5d70a75019e58983171845018e32c866b09d200fc24986fd053a2e1c18882e10f1243aa030c1e72016188202fc231143500c60338c36804b307462a9081186d005e58a80171652009459686c90b7e42fc25c8030804b2c245958061163e1bf432c849109da19bc00b8891112a017c01289a500320dd40fc827680c31a9402d8ecd15ca0d0c536405f86da415c58f859115fd00c6595908314d9005e0028017165a00c457f81e300be016c58f89231611017e1a28ae4802f018494c8af5000a078c23785d500be005a030ca6d000a0d240f1405f9e72017c1ac8a0080bf461c595405d8cd6124c8ed922680b30274455405780ae2f942728bdc80af13ac2738c2080a3153c9048548809f3aac3ea8626806f138401b404d8cae1af2024c033089d011e02483e4807f1a4c37440398492025201ac383078e0e6a005c0e100161f62012c7f101061fba004c009006a00e429084790bd60fd42e0800509c2089c01d871d01560f4c10d92750176065c0d084b91eb63b8c012808f01420ea48d78304807301042498511007e16e4023834915522a1c01c82330f460e9c4fa40479cae0d24091403f800a25b44f1834b068625fc72b89908073037455440358d9600d2008c28717e9002e34983ef077d00260028039001600244d18347169100260058009099d002e0058bcb174a0d2c72b8afc801713140058009801200e40238011049a124c32f85110d260b3c16183c50f121b9c4f185550ce200fc4bf40478072010e0e680108013002401c800506ed002601c80090082197c1f6846f00ad00260048041898a00f600e84ce801303e401e803911b22374249865f000a268c2dc81cd21e600243db87bf0f820e5c1ca86d902b61e443998585098e129c2cb83f30212041c2838505019e11d47fc87830f021b3c37682a3037634641058252807b124c01c8005134643cc3db87bd0fee2f2c32f85110d260cf435e803f15f900e655b8a99098a17dc6264035800a010a00ec1510002002c01a921321a63f641a6921d007205343d284e9244e4154020400b806a0ab4332800b0f461e847d2876d003a04a460e8a3d02a2484c7ec860f137a2c4494d8811182e4a648a88cbd0cae304200ec035003a00f2005c035003a002c01ecb4f1835002e01a86650252002c01e4041946a3d143084035803a00d472b80050082000402383a3156e257c4f58a6709d2487404381e903de2ac48bb8655006642648a84047800a011c1a489ba808f0014023834912e5011e32d8005008e13a48bb4047869226f2020c01d006a0d9c79b4035956600141a489b8803b001400e8b4f051617d4149801d006a034402086632132014423780471f620c9c4388e7d009700a424240478b8a198c14986bb0d6e090c91d87bb24b2424c1c280e500e20c9c43882b71cfa01b4360404183c60d2455740038baa0fb400181d2803b00d400e8000807b4a645d24039a53202ba00ec5f5017a078c60880cd181e19ac14385b509d211bc00e4035806a17d401c86cb008500e60808001007226ec2ae86570b621a4c23783ed051625242b385d90fba103c3b6822f24063fa44b94039850e00e42ec8231020216c4288869307da36649354039869227ac06d929900a100d600085d50d4a17d401a86cb0646157440587871c6a410405740359376033401a84f317f900d61f685d50b6214443498a3b04623d0c81840338cb2196c32b8aae80571b240484027870215542ac8b7e8043284450d866f003e008450e84ed004e279c32d8f4122ee1fbc4fb8f391cea13dc3558fc1143228341a6838107fe13ec2b780d7029e01740208153023a069a013c0211d9a007a010c021003e13f401392991415009e50d8a0f0cb212e45088027197a27dc0188681141a46341fd40279436196450884910fe21fe43c5815b0946416c7678393142a283485980288043007c27e8a1b1422279c7a087f9133a056c5058ecf0112) (ReplayFast.packedGroup 6 0x16fc33780050ec61db453083dd1f362a4403085231c9900ce007866f00021254272800520aa1e8436c87630db61db43d5850508d200b401980358cb249ec1e5403380522a6a016c009085e2ada00dc0010bea01a401b80af002212e43a88f22800f171c94c800f0002001c56880b9003600bc566401b8cde13942fa801b0fba1db4016805900661a1a016c5ed0cfe40b4557401b800a078c14387f501c200a45504007a53213842e58409001e000424a84e5000a001c05c866f0cae040c09b83ab0fee1fc43f783930f0e1e2c3c282b909660f1c1c1801b076a1d9c37f871b05c6444c01a401b8cae006c4b784670dba257200ad2990011001e94c80232532003c00080092532001482086c912d2001401485b909ca1254288865720821b2494c8693154a0fbc1f08ad30f6a19bc3cc87f7086612c2000c0050022005400085cb09c24a640038ac112c62b2405c802d158a00be3649040805b0a1c3378103026e15741d587f7153e0e4c3c385830db9001e94c804c80030054008803d005e00540038005002200b461d89cd176a1354237800120b642043c7858f0f0e14ea016c6cb002200b2003c0110d922edc61e8ac9189219bc024800116f61a54003402f802a00140088045005e45c40278ac1151e000425c8330808b0054028403d857e00f2017c011000a01da00ac015005e00140088345139900be7b88011005a00540028011068a273a00ac6630b8a001400880150cde00bc00e8f71213212440158a61139e02f439c82231cae2c9452681f522a22044621402f804e17140088b7b14fa42fc016c02b000100562e38663000a00445da89cd189204a425c84d508de0a1c149804b1d29003e007802d005e0054008800500460d244e640158b8e19d402290550f4a053400a837106d900be007802d005e171c022402f89da0044017807500aa00bc0088000805f102401386630b8a13b4002801100ba218c91f8ac5101200e47e08ac2805b003c33185c50cea13b494c8045005a00bc32c923f0f5e014a017c4ed00220074000849520220fb43d29079029a178c84f402d801e4a6402285c5217e0afc33186750d4a001400886cb002a00b44e6802f068a2de2017c0050022273435285c5217e1b2c94c8663055a088c72b8a4b25362c8c0658086805b124433a84ed170e00bc0fc8e110f123b4c1ac83570b2a176c0328a590726115a00ac0050022015a007c005002200b4007801500b6015e00e805680b74a64022867509da416c3c487631e721ebc35583710a0d00560079299008a004461d8c0f03f20d341a992d11701003e94c8045000a005400781e2802b19d427686910022195c0038001092a404415e8b870f4a1fbc314814c800f195c248905b0a2e001c3c8829d0029012632b8075055a124482d80070f2200560e587f90845003e33a9299008a13b4008800f00ea124432c805b22ee2b7c58f400f801e19641a28b5c801f0044007834516e5003e27691770cea125403182bd170e00bc25884b3002a2d7447a81af03621fbc007402d805a008c2768005009201b48bb806b000a0044038896280db195c0f1834514fd01ae016804900d600144af834514f101ae24a867509da2e1c017878907950126011867509da1a9403a8049092245dc036804509c201fc0d682bd002201aa036c01100b601ae72b8a6a80b71bf40fc8375057900b61a1802c80ab125480887a5003e0532016c02d002200740138b62805f1e5436d8fc510121ee42c782da805b19d427686a500221244330802d008a172c270805106da00645c381ad08ce1e2485383930b4210a436e92610a0212e40174051857e0136008803c805b0afc33a84ed002200f433083ed007e0b14410402592461352008c02500221a9436584df203d003e31782a9252e1a2c08c800f0e1d009600886a51d9a1644016802517aa009c54d4025804a0d0c012801106a616fc3528591153a008c27686751fce4404532880921ae1b6c3b68aa3218e01342ca8aa10cc612a2016c025002201ec0f888690089009602d80110d4a3b3401280110d4a1644044802d08420142012c0110b224a64016805109ee202436d80050022136c01684ed0b22014438b83f91f76190c2478649093a126c012405194ee009c5aa4025805a12c41d785bf004a0ec41c085e700d601442b88928805b29ec0138b6e804b12c41d783b10702179c95480eb005900460a98f5509be00140378591004a015424283f700223c3c2bc8e9680ab16fc20e8bf7004e2aa2012c4df00b600140378591004a271c5b881a9046616ec34a846907d601542df841d186e009c55f4055890a30d46a485d700d9009602d806f00e601e402a802480db36640364025827611a41f580252102009c568405580e6016c037805508d204ea02ac06f09be41dc36584b900aa135c787861704e1015625c90771e1e185c02a90588073198c2e2803880f301cc02d800500de2adc013805680e73b34037c073000a137c03784b90d920a4c74f87d7004e1d22039c4fd09be01ca008c011135d015e06389ba80831994011403b8ba646b40e34039883215048a840278076009c01c83410056007201cc03b000a00a4020834300722d4c5b68f410fe23f1402b8b7709fa26ac25c83fb01ed015e2c28b60807300ec00280290686196c1a48983130e10147a084eb0702))) (q (q (ReplayFast.packedGroup 5 0xa003c00b000e0004006834516e10036008801f03f1002e0018681000e0004002800b06d200a47e68bdf09aa139c0be902f0bae0314615400b80261b244f44003801e000c00582a1001a001c2dd83ed0d26000400984d5185e2dbc14382330075003e0018b4f0017003400385bb0006002c1f68693000230c458e873714890036003800300160004006800f0542004c1a28b6e802700241a28b6c801f000419f8b70801b19942498001055a0034007910d0c1e1b2c94d8c37163a454496d8970801f00340a192690f421db461b927b16390036156866500223de400685c5008e0752006c665055a3de42f6800500220034307929b03aa1e9c02383bd022215b485d8f610115003615686651ef200440aa81d4801707e43a1834d25a1000e0038493000a002c27492270f4a20340068027008610c400b8fc10006135401c8b30801b002c003802309d207e40068c4d00ba29b2005c00100220d240918327004600ac04d8c28801311bc008904f0056028a003c1a90003003c00080070016004c004802f004e13940028015137631344d040158692001a004c013057e00240004013804e00141a481e32402278a005c00f0002004c82a87a30f0e002c00282d10812001c1a489e10ad614944aa4013801e001c0058013004e00045e5801518a9004e013866300262f2c36590248027009c00084d508de00c2005c00f0002001c00280290042004c03a8005004e26ec0138c0f004e135400283470a220a1c3fa8b5500be002a010c02709aa004c008801d004a41541f6846f0f461ab42ec83430041009601384d5006e464a009c027000a12e426a802500d200dc0408e9f050e00a44d640078026001c011401b80122b42003c00f0002004c020800709ca001400d8129097200cc26a8069006e268478f83450d763d645a34033801e000400380130082006c094800509aa01a4046401b8036004c0208007001e000427280051796278c82a85bb189a1e8c62a8f710d9600cc5c682ad15be088c52f929b0306454462b4033800a0d144f1401b801e004c0038001015e415436c87ab000202bc60e804109ca0014282846f08d20112009c007001e00042728005003600cc332801320aa1e8436c87630db61db43d5850508d200d401e8045825200a45e9403d80220074002916c806b19bc01a4013801e0004002803d134602bc1a288d911ba1964337849509ca1a4c5a48adf15fa32f43f887ef1f8a1e2c3c282a70f7243bc8b384b307e20fcc0748012807b19940028129133e0d145a78b448067003c00384b90036000424a8005002200cc0578a99152a00ac2f4803d0f4216140148a88807b) (ReplayFast.packedGroup 3 0x248c54e400d8cb2009c00687f11f8a1e2c2c284cd0726004c94c80050052009c54e4013a532138400d8aa920ee1c74365400d801a3e6c2a880272532124c491858510fe1e84233802d088a2aea006d29909c20034013800f2326006a007c0050051003601392991539002e32c84930dfa049c33584e9007e0af45c38019025e1e243f78467019e133495384a71f360e4c1e680ed0216086436e870310be3cea003c00100064a64003400380060004008800b068a2d9a005c001000600446118007002219640058c2525a2395c51f834d00ce1042005c00500220a840158076800f004455c8011004e308a001c0071cae)) (q (ReplayFast.packedGroup 2 0xc0028001000e1b248b889610017009c4e24007800200140018011137e001c4e2802712c2018c4d840078006001400089c68007000c0008011003a0d145ac400380064a6404980032532138400385cb00020014013800b001a19a4336800f003601f456b400f801e0004001800709c24a64013918b1576) (ReplayFast.packedGroup 1 0xe000c0008005002226fc00689c30016258494c81a9136200244e2400b8002000c002800a801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27981 : (runProg 6 (evenMask 217) (s27981,get4 s27981 0) p27981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h48 h64 h78 h79 h87 h96 h106 h107 h112 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R Z5216 u87 87),Z967,Z967⟩,⟨(R u117 Z1913 117),(R Z5762 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2884 u64 64),(R Z7291 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4304 u124 124),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1186,Z5335,Z1186,Z1186⟩,⟨Z2068,Z6054,Z2068,Z2068⟩,⟨(R u121 Z3038 121),Z7640,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4588 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z5461 u124 124),Z1374,Z1374⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6430 u44 44),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3415,(R Z7822 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z734 79),Z5103,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5574 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2718 u124 124),(R Z6873 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5249 u87 87) u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,(R Z5792 u107 107),Z1961,Z1961⟩,⟨Z2907,(R Z7443 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z253 u14 14),Z4376,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1242 57),Z5367,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨(R u126 (R (R Z3208 u94 94) u125 125) 126),(R Z7679 u44 44),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z543 u107 107),Z4678,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1422,Z5484,Z1422,Z1422⟩,⟨Z2560,(R Z6514 u44 44),Z2560,Z2560⟩,⟨Z3491,(R (R Z7844 u44 44) u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z5135 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1744,(R Z5668 u106 106),Z1744,Z1744⟩,⟨(R u117 Z2741 117),(R Z7021 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R Z4236 u87 87),Z88,Z88⟩,⟨(R u117 Z1059 117),(R (R Z5280 u87 87) u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z5829 u124 124),Z1995,Z1995⟩,⟨(R u121 Z2932 121),Z7514,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4473 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,Z5391,Z1291,Z1291⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6262,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R Z3259 u125 125),(R Z7722 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5058 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u125 125),Z5526,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2648,Z6630,Z2648,Z2648⟩,Z3572⟩,⟨⟨(R u65 Z845 65),(R Z5159 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z5698,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2782 117),Z7083,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4272,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),Z5313,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2027,Z5970,Z2027,Z2027⟩,⟨(R u57 Z2956 57),(R Z7600 u44 44),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4516 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1337 u94 94),(R Z5421 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6342,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3352,(R Z7786 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z640 79),(R Z5079 u107 107),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1571,(R Z5547 u106 106),Z1571,Z1571⟩,⟨Z2680,(R (R Z6687 u44 44) u64 64),Z2680,Z2680⟩,Z3637⟩,⟨⟨Z913,Z5189,Z913,Z913⟩,⟨(R u68 Z1862 68),(R Z5724 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),(R Z7201 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5221 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,(R Z5767 u106 106),Z1924,Z1924⟩,⟨Z2893,(R (R Z7391 u44 44) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z207 65),Z4324,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),Z5352,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2080 u112 112),Z6078,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R Z3074 u64 64),Z7657,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z456,(R Z4606 u107 107),Z456,Z456⟩,⟨Z1390,(R Z5467 u106 106),Z1390,Z1390⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6458,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3422,Z7830,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z739 79),Z5107,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1694 65),Z5580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),Z6934,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4178 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5257 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,(R Z5803 u107 107),Z1970,Z1970⟩,⟨Z2911,(R Z7475 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z268 78),(R Z4384 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1254 57),Z5372,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2160 u44 44),Z6170,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3233 u64 64),(R Z7683 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4690,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5495,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2585,(R Z6529 u64 64),Z2585,Z2585⟩,⟨Z3500,(R (R Z7848 u44 44) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),Z5142,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1762 u106 106),(R Z5674 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),(R Z7026 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4252 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5288 u87 87),Z1076,Z1076⟩,⟨Z2005,(R Z5836 u124 124),Z2005,Z2005⟩,⟨(R u121 Z2937 121),Z7555,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4482,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u30 Z1299 30),Z5396,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2318 u46 46),Z6294,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3292 126),(R (R Z7726 u44 44) u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5063 u87 87) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5531,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2661,(R Z6657 u46 46),Z2661,Z2661⟩,Z3578⟩,⟨⟨Z859,Z5166,Z859,Z859⟩,⟨(R u4 Z1825 4),Z5704,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2786 117),Z7112,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4278 u107 107),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),(R Z5318 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2032 48),Z5986,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,Z7620,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z389 1),Z4538,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5427,Z1341,Z1341⟩,⟨(R u48 Z2404 48),Z6358,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,(R (R Z7790 u44 44) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z682 78),Z5084,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u79 Z1598 79),(R Z5553 u107 107),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2693,Z6782,Z2693,Z2693⟩,Z3645⟩,⟨⟨Z917,(R Z5196 u87 87),Z917,Z917⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨(R u117 Z2834 117),(R Z7233 u44 44),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z5226 u87 87) u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1943,(R Z5778 u106 106),Z1943,Z1943⟩,⟨Z2898,(R Z7422 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z214 65),Z4345,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5357,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),(R Z6098 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7670,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4626,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1394,(R Z5472 u106 106),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6474 u44 44),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,(R Z7834 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z743 79),Z5114,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1706,Z5655,Z1706,Z1706⟩,⟨(R u53 Z2729 53),Z6968,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4192 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5263 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R Z5810 u107 107),Z1974,Z1974⟩,⟨(R u57 Z2920 57),(R Z7480 u44 44),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,Z4406,Z281,Z281⟩,⟨(R u121 Z1271 121),(R Z5377 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z6190,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3242,Z7699,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z574 68),Z4708,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u30 Z1450 30),(R Z5500 u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2611,Z6594,Z2611,Z2611⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z5148 u106 106) u107 107),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1782,Z5681,Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4259,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1093 30),(R Z5299 u87 87),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2011,(R Z5857 u124 124),Z2011,Z2011⟩,⟨(R u121 Z2944 121),Z7569,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4496,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨(R Z2342 u125 125),Z6306,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,Z7730,Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5069 u87 87),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1555 32),Z5537,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,(R Z6669 u64 64),Z2666,Z2666⟩,Z3593⟩,⟨⟨Z887,Z5178,Z887,Z887⟩,⟨(R u4 Z1837 4),(R Z5712 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R Z7140 u44 44),Z2806,Z2806⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4291,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,(R Z5324 u124 124),Z1137,Z1137⟩,⟨(R u48 Z2047 48),Z6006,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3003 57),(R Z7625 u44 44),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4556 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z5445 u107 107),Z1347,Z1347⟩,⟨Z2412,(R Z6386 u46 46),Z2412,Z2412⟩,⟨Z3376,(R Z7803 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z691 78),Z5090,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5558 u107 107),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2699,(R Z6825 u46 46),Z2699,Z2699⟩,Z3672⟩,⟨⟨Z938,(R Z5204 u87 87),Z938,Z938⟩,⟨(R u53 Z1888 53),Z5746,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2846 117),(R Z7260 u44 44),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5231 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1951,(R (R Z5783 u106 106) u124 124),Z1951,Z1951⟩,⟨Z2903,(R Z7433 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z228,Z4356,Z228,Z228⟩,⟨(R (R Z1233 u87 87) u96 96),Z5362,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2102 57),Z6118,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),Z7675,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4636,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1407 32),(R Z5477 u107 107),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6498,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,Z7840,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z747 79),Z5130,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1729,Z5662,Z1729,Z1729⟩,⟨(R u53 Z2736 53),(R Z6981 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4208 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5273 u87 87) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1981,Z5824,Z1981,Z1981⟩,⟨(R u57 Z2927 57),Z7501,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4411 u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1279 121),(R Z5382 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R Z6214 u44 44),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3246,Z7715,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z586 68),Z4720,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5521,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2635,(R Z6614 u46 46),Z2635,Z2635⟩,Z3539⟩,⟨⟨(R u1 Z823 1),(R Z5153 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,Z5693,Z1803,Z1803⟩,⟨(R u53 Z2760 53),(R Z7048 u44 44),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4267,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5304 u87 87) u124 124),Z1108,Z1108⟩,⟨Z2021,(R Z5870 u124 124),Z2021,Z2021⟩,⟨(R u57 Z2949 57),Z7582,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4509,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,(R Z5412 u124 124),Z1329,Z1329⟩,⟨(R Z2347 u125 125),Z6326,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z7778 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z635 78),Z5074,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1562 32),(R (R Z5542 u106 106) u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2671,(R Z6678 u44 44),Z2671,Z2671⟩,Z3619⟩,⟨⟨Z899,Z5183,Z899,Z899⟩,⟨(R u68 Z1854 68),(R Z5717 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),(R Z7164 u44 44),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3826⟩⟩,⟨⟨⟨Z175,Z4298,Z175,Z175⟩,⟨Z1153,(R Z5330 u106 106),Z1153,Z1153⟩,⟨Z2059,Z6022,Z2059,Z2059⟩,⟨(R u57 Z3013 57),Z7634,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4572 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,Z5450,Z1364,Z1364⟩,⟨Z2441,Z6406,Z2441,Z2441⟩,⟨Z3385,(R (R Z7811 u44 44) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5096,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5563 u124 124),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R Z2714 u124 124),(R Z6838 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3682⟩,⟨⟨Z952,(R Z5210 u87 87),Z952,Z952⟩,⟨(R u117 Z1905 117),(R (R Z5753 u106 106) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),(R Z7282 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u87 87),(R Z5217 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1914 117),(R Z5763 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2885 u64 64),(R Z7303 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),Z4310,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1191 32),Z5336,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2072,Z6066,Z2072,Z2072⟩,⟨(R u121 Z3040 121),Z7641,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z436,(R Z4592 u107 107),Z436,Z436⟩,⟨Z1375,Z5463,Z1375,Z1375⟩,⟨(R u48 Z2463 48),Z6438,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3417,(R Z7824 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z736 79),Z5104,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R (R Z6874 u44 44) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5250 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R (R Z5793 u107 107) u124 124),Z1965,Z1965⟩,⟨Z2908,Z7455,Z2908,Z2908⟩⟩,⟨⟨(R Z254 u14 14),(R Z4381 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1244 57),Z5368,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6146,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7680 u44 44),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨Z546,Z4679,Z546,Z546⟩,⟨Z1423,(R Z5485 u124 124),Z1423,Z1423⟩,⟨Z2576,(R Z6517 u46 46),Z2576,Z2576⟩,⟨Z3493,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),Z5137,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1750,(R (R Z5669 u106 106) u124 124),Z1750,Z1750⟩,⟨(R u117 Z2742 117),(R Z7022 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4238 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5282 u87 87) u107 107) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1998,Z5831,Z1998,Z1998⟩,⟨(R u121 Z2933 121),(R Z7521 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4475 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u30 Z1293 30),Z5392,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6270,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3260 u125 125),(R (R Z7723 u44 44) u46 46),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z599,(R Z5059 u87 87),Z599,Z599⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5527,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2649,(R Z6634 u44 44),Z2649,Z2649⟩,Z3574⟩,⟨⟨(R u65 Z849 65),(R Z5161 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5699 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2783 117),Z7087,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4274 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),Z5315,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2028,Z5974,Z2028,Z2028⟩,⟨(R u126 (R u121 Z2977 121) 126),Z7602,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4520 u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z5423,Z1338,Z1338⟩,⟨Z2401,(R Z6346 u64 64),Z2401,Z2401⟩,⟨Z3353,(R (R Z7787 u44 44) u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z641 79),Z5080,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1591 79),(R (R Z5548 u106 106) u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2681,Z6702,Z2681,Z2681⟩,Z3641⟩,⟨⟨Z914,(R Z5191 u124 124),Z914,Z914⟩,⟨(R u68 Z1863 68),Z5726,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z7221,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z5223 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1925,(R Z5774 u106 106),Z1925,Z1925⟩,⟨Z2894,Z7400,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z208 65),Z4328,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1205,(R Z5353 u106 106),Z1205,Z1205⟩,⟨(R Z2081 u112 112),(R Z6082 u44 44),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7659 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4608 u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1391,(R Z5468 u106 106),Z1391,Z1391⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6462,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3424,(R Z7831 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z740 79),Z5109,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1698 65),(R Z5581 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),(R Z6941 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4186,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5259 u87 87) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,(R (R Z5804 u107 107) u124 124),Z1971,Z1971⟩,⟨(R u57 Z2914 57),Z7477,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4386 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1265 121),(R (R Z5373 u106 106) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u46 46),Z6174,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),(R (R Z7684 u46 46) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4692,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5496 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2607,Z6570,Z2607,Z2607⟩,⟨Z3501,(R Z7852 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z756 79),Z5144,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1763 u106 106),(R Z5676 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2748 117),(R (R Z7027 u44 44) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4254,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1087 30),(R (R Z5289 u87 87) u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2007,Z5853,Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R Z7556 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4484,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u30 Z1300 30),Z5403,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2319 u46 46),Z6298,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7727 u46 46),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5064 u87 87) u107 107),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R u30 (R Z1525 u14 14) 30) u62 62),(R Z5533 u107 107),(R (R u30 (R Z1525 u14 14) 30) u62 62),(R (R u30 (R Z1525 u14 14) 30) u62 62)⟩,⟨Z2662,(R Z6658 u46 46),Z2662,Z2662⟩,Z3579⟩,⟨⟨Z864,Z5168,Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5706 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u126 (R u117 Z2787 117) 126),(R Z7113 u44 44),(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4282,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,Z5319,Z1132,Z1132⟩,⟨Z2033,Z5994,Z2033,Z2033⟩,⟨(R u57 Z3000 57),Z7621,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4540,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1342,(R Z5428 u124 124),Z1342,Z1342⟩,⟨(R u48 Z2406 48),Z6370,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3372,(R Z7791 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z685 78),(R Z5085 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5554 u107 107),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2695,(R Z6792 u64 64),Z2695,Z2695⟩,Z3647⟩,⟨⟨Z928,(R (R Z5198 u87 87) u106 106),Z928,Z928⟩,⟨(R u53 Z1874 53),Z5739,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2835 117),(R Z7234 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5227 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),(R Z5779 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2899,Z7423,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z218 65),Z4346,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5358,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4628,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1395 32),(R Z5473 u107 107),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6482,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,(R Z7835 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z744 79),Z5127,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u53 Z2731 53),Z6971,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4196 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5265 u87 87) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R (R Z5811 u107 107) u124 124),Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R (R Z7482 u44 44) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4408,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1274 121),(R Z5378 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3243,(R Z7700 u44 44),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z577 68),(R Z4710 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1453 30),Z5502,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,Z3534⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5149 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1787,Z5683,Z1787,Z1787⟩,⟨(R u53 Z2756 53),Z7034,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4260,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1099,(R (R Z5300 u87 87) u124 124),Z1099,Z1099⟩,⟨Z2012,Z5859,Z2012,Z2012⟩,⟨(R (R u121 Z2945 121) u125 125),Z7572,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),Z4500,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,Z5408,Z1317,Z1317⟩,⟨(R Z2344 u125 125),Z6314,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3331,(R Z7731 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5070 u87 87) u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1557 32),Z5538,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2667,(R (R Z6673 u44 44) u46 46),Z2667,Z2667⟩,Z3596⟩,⟨⟨Z888,Z5179,Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z5713 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2807 53),(R Z7141 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4292,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,Z5326,Z1146,Z1146⟩,⟨(R u48 Z2050 48),(R Z6010 u44 44),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3010 57),(R (R Z7626 u44 44) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4560 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,Z5446,Z1349,Z1349⟩,⟨Z2413,Z6390,Z2413,Z2413⟩,⟨Z3380,(R (R Z7808 u44 44) u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z693 78),(R Z5092 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1611 32),Z5560,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2704,Z6827,Z2704,Z2704⟩,Z3674⟩,⟨⟨Z940,(R (R Z5205 u87 87) u124 124),Z940,Z940⟩,⟨(R u53 Z1891 53),(R Z5747 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2857 u87 87),(R Z7261 u46 46),(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z5232 u87 87) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,(R Z5785 u106 106),Z1952,Z1952⟩,⟨Z2904,Z7435,Z2904,Z2904⟩⟩,⟨⟨(R Z249 u14 14),(R Z4360 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1234 u96 96),(R Z5363 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7676,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4640 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1412 32),(R (R Z5478 u107 107) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3477,(R Z7841 u64 64),Z3477,Z3477⟩⟩,⟨⟨(R u79 Z748 79),Z5132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1734,(R (R Z5663 u106 106) u107 107),Z1734,Z1734⟩,⟨(R u117 Z2737 117),Z6989,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4212 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1044,Z1044⟩,⟨Z1982,(R Z5825 u124 124),Z1982,Z1982⟩,⟨(R u57 Z2928 57),Z7506,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4418,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1280 121),(R Z5386 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z6218 u46 46),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3247,(R Z7717 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z587 68),(R Z4726 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5522 u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2639,Z6618,Z2639,Z2639⟩,Z3540⟩,⟨⟨Z833,(R (R Z5154 u106 106) u124 124),Z833,Z833⟩,⟨(R Z1813 u107 107),Z5694,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2763 53),Z7068,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4268,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R (R Z5307 u87 87) u124 124),Z1114,Z1114⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R u57 Z2950 57),Z7585,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4510,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,Z5414,Z1330,Z1330⟩,⟨(R u126 Z2382 126),(R Z6330 u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3339,(R Z7781 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z637 79),Z5076,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1564,(R Z5543 u106 106),Z1564,Z1564⟩,⟨Z2675,(R Z6682 u44 44),Z2675,Z2675⟩,Z3620⟩,⟨⟨Z901,(R Z5184 u124 124),Z901,Z901⟩,⟨(R u68 Z1857 68),(R Z5720 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),(R (R Z7166 u44 44) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4300,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1154,(R Z5331 u107 107),Z1154,Z1154⟩,⟨Z2060,Z6038,Z2060,Z2060⟩,⟨(R u57 Z3014 57),Z7635,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4574 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R Z5451 u124 124),Z1368,Z1368⟩,⟨(R u79 Z2442 79),Z6418,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3386,(R Z7818 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5098,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5565,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2715,(R Z6852 u46 46),Z2715,Z2715⟩,Z3683⟩,⟨⟨Z958,(R (R Z5212 u87 87) u106 106),Z958,Z958⟩,⟨(R u117 Z1907 117),(R (R Z5757 u106 106) u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z7284 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u87 87),(R Z5218 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1917 117),(R Z5764 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2891,Z7385,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z202 65),Z4312,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1196 32),(R Z5337 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2077 u112 112),Z6070,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R Z3050 u107 107) u124 124),Z7654,(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨Z440,(R Z4602 u107 107),Z440,Z440⟩,⟨Z1388,(R (R Z5464 u106 106) u107 107),Z1388,Z1388⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z6442,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3418,(R Z7825 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z737 79),(R Z5105 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1689 65),Z5577,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R Z6875 u44 44),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5252 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z5795 u107 107),Z1966,Z1966⟩,⟨Z2909,(R Z7457 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z262 78),(R Z4382 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1248 57),Z5369,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6150 u44 44),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3211,(R (R Z7681 u44 44) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z548 4),Z4680,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1441 u96 96),Z5487,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2581,Z6522,Z2581,Z2581⟩,⟨Z3495,(R Z7846 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R Z5139 u107 107),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1760 u106 106),(R Z5671 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2744 117),Z7024,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4240 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5284 u87 87) u107 107),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,(R Z5832 u124 124),Z2001,Z2001⟩,⟨(R u121 Z2934 121),(R Z7534 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4476 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u30 Z1294 30),Z5393,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2295,(R Z6274 u44 44),Z2295,Z2295⟩,⟨(R Z3261 u125 125),(R Z7724 u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z618,(R Z5061 u87 87),Z618,Z618⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5528,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2658,Z6642,Z2658,Z2658⟩,Z3575⟩,⟨⟨(R u65 Z851 65),(R (R Z5162 u107 107) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u126 (R u117 Z2784 117) 126),(R Z7094 u64 64),(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4275 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),Z5316,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨(R u126 (R u121 Z2979 121) 126),(R Z7604 u64 64),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨Z384,Z4524,Z384,Z384⟩,⟨(R Z1339 u94 94),Z5425,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u48 Z2402 48),Z6350,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3355,(R Z7788 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z679 78),Z5082,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1592,(R Z5550 u106 106),Z1592,Z1592⟩,⟨Z2684,(R Z6710 u64 64),Z2684,Z2684⟩,Z3642⟩,⟨⟨Z915,(R Z5193 u87 87),Z915,Z915⟩,⟨(R u68 Z1864 68),Z5728,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),Z7229,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5224 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1936,(R Z5775 u106 106),Z1936,Z1936⟩,⟨Z2895,(R Z7410 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z212 65),(R Z4332 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1221,(R Z5354 u107 107),Z1221,Z1221⟩,⟨(R Z2082 u112 112),(R Z6086 u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7663 u46 46),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4612 u107 107) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1392,(R Z5469 u106 106),Z1392,Z1392⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z6469,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3425,(R Z7832 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z741 79),Z5111,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1700 65),(R Z5585 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2727 53),(R Z6942 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5260 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,(R Z5806 u107 107),Z1972,Z1972⟩,⟨(R u57 Z2917 57),(R Z7478 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4392,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1268 121),(R Z5374 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6182,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3235 u64 64),(R Z7686 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4696,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5498,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2608,(R Z6582 u44 44),Z2608,Z2608⟩,Z3503⟩,⟨⟨Z758,(R Z5145 u124 124),Z758,Z758⟩,⟨(R Z1764 u106 106),(R (R Z5677 u107 107) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),(R Z7028 u44 44),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4256,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5291 u87 87),Z1088,Z1088⟩,⟨Z2008,(R Z5854 u124 124),Z2008,Z2008⟩,⟨(R u121 Z2942 121),(R (R Z7560 u44 44) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4489,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z5404,Z1302,Z1302⟩,⟨(R Z2320 u46 46),Z6302,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,(R Z7728 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5065 u87 87),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1553,Z5534,Z1553,Z1553⟩,⟨Z2663,Z6662,Z2663,Z2663⟩,Z3581⟩,⟨⟨Z882,(R Z5169 u124 124),Z882,Z882⟩,⟨(R u4 Z1831 4),(R (R Z5708 u106 106) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z7114 u46 46),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4284,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,Z5321,Z1134,Z1134⟩,⟨(R u48 Z2038 48),Z5998,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3001 57),(R Z7622 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4544 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1344,Z5430,Z1344,Z1344⟩,⟨(R u48 Z2407 48),Z6378,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3373,(R Z7795 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z687 78),Z5087,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5555 u107 107),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2696,Z6818,Z2696,Z2696⟩,Z3651⟩,⟨⟨Z932,(R (R Z5199 u87 87) u107 107),Z932,Z932⟩,⟨(R u53 Z1879 53),Z5742,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),Z7242,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5229 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),(R (R Z5780 u106 106) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2900,Z7428,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z219 65),Z4347,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u87 87),Z5359,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7673 u44 44),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4632,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1398,(R Z5475 u107 107),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6486,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3443,(R (R Z7836 u44 44) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z745 79),(R Z5128 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1720,Z5659,Z1720,Z1720⟩,⟨(R u53 Z2732 53),(R Z6977 u44 44),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4198 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z5268 u87 87) u106 106) u107 107),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1976,(R Z5813 u107 107),Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z7487 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4409 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1276 121),(R (R Z5379 u106 106) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),Z6206,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3244,(R Z7701 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z580 68),(R Z4712 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,(R Z5503 u124 124),Z1473,Z1473⟩,⟨Z2623,Z6606,Z2623,Z2623⟩,Z3536⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5151 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1788,(R Z5684 u124 124),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z7035 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4265,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R Z5302 u87 87),Z1103,Z1103⟩,⟨Z2013,(R Z5861 u124 124),Z2013,Z2013⟩,⟨Z2946,(R Z7573 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z365 68),(R Z4501 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,(R Z5409 u124 124),Z1322,Z1322⟩,⟨(R Z2345 u125 125),Z6318,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3333,(R Z7732 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z631 78),(R Z5072 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1558 32),(R Z5539 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2668,(R (R Z6674 u44 44) u46 46),Z2668,Z2668⟩,Z3601⟩,⟨⟨Z895,(R Z5180 u124 124),Z895,Z895⟩,⟨(R u68 Z1851 68),(R (R Z5714 u106 106) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2808 53),(R Z7144 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4295,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,Z5328,Z1151,Z1151⟩,⟨Z2053,(R Z6014 u46 46),Z2053,Z2053⟩,⟨(R u57 Z3011 57),(R Z7631 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4565 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5448,Z1358,Z1358⟩,⟨Z2415,Z6394,Z2415,Z2415⟩,⟨Z3382,(R Z7809 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z696 78),(R Z5093 u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1612 32),Z5561,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2705,(R Z6828 u64 64),Z2705,Z2705⟩,Z3675⟩,⟨⟨Z941,(R Z5207 u87 87),Z941,Z941⟩,⟨(R u117 Z1900 117),Z5749,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2859,(R Z7264 u64 64),Z2859,Z2859⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4152 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5234 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R (R Z5787 u106 106) u124 124),Z1954,Z1954⟩,⟨Z2905,Z7438,Z2905,Z2905⟩⟩,⟨⟨(R Z250 u14 14),Z4366,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,(R Z5364 u107 107),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z7677 u64 64),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u79 Z525 79),Z4648,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 Z1413 32),(R Z5480 u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6510,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,(R Z7842 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),Z5133,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1735,(R Z5664 u106 106),Z1735,Z1735⟩,⟨(R u117 Z2738 117),(R Z6991 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4216 u87 87) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5276 u87 87) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z5827,Z1984,Z1984⟩,⟨(R u57 Z2929 57),Z7510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,Z4420,Z334,Z334⟩,⟨Z1282,(R (R Z5387 u107 107) u124 124),Z1282,Z1282⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z6226,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3257,(R Z7718 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z589 68),(R Z4728 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5523 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2645,Z6622,Z2645,Z2645⟩,Z3543⟩,⟨⟨(R u65 Z840 65),(R Z5156 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5695 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2780 117),Z7071,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4270,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,(R Z5309 u87 87),Z1115,Z1115⟩,⟨Z2025,Z5958,Z2025,Z2025⟩,⟨(R u57 Z2954 57),(R Z7587 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4511,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1335 u94 94),(R Z5416 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u78 Z2383 78),(R Z6334 u46 46),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3341,(R Z7782 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z638 79),Z5077,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1566,(R Z5545 u106 106),Z1566,Z1566⟩,⟨Z2677,(R (R Z6685 u44 44) u64 64),Z2677,Z2677⟩,Z3633⟩,⟨⟨Z908,Z5186,Z908,Z908⟩,⟨(R u68 Z1859 68),(R Z5721 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),(R Z7197 u44 44),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4302 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z5332,Z1182,Z1182⟩,⟨Z2062,Z6042,Z2062,Z2062⟩,⟨(R u57 Z3015 57),Z7637,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5453,Z1372,Z1372⟩,⟨(R u79 Z2443 79),Z6422,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3412,Z7820,Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5099 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5572,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2716 u124 124),(R Z6869 u44 44),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3684⟩,⟨⟨(R Z964 u87 87),(R (R Z5213 u87 87) u107 107),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1909 117),(R (R (R Z5758 u106 106) u107 107) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2882,(R Z7285 u44 44),Z2882,Z2882⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5219 u87 87) u124 124),Z970,Z970⟩,⟨Z1919,(R (R Z5765 u106 106) u124 124),Z1919,Z1919⟩,⟨Z2892,(R Z7389 u44 44),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z206 65),Z4316,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),Z5339,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7656 u46 46),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z450,(R Z4604 u107 107),Z450,Z450⟩,⟨Z1389,(R Z5465 u106 106),Z1389,Z1389⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6450,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3420,(R (R Z7826 u44 44) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z738 79),(R Z5106 u107 107),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1692 65),(R Z5578 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R (R Z6877 u44 44) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5255 u87 87) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,(R Z5802 u107 107),Z1968,Z1968⟩,⟨Z2910,(R Z7474 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z263 78),(R Z4383 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1250 57),(R Z5370 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6162,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3232 u64 64),(R Z7682 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4684 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5494,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2582,Z6526,Z2582,Z2582⟩,⟨Z3498,(R (R Z7847 u44 44) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),Z5140,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1761,(R Z5672 u107 107),Z1761,Z1761⟩,⟨(R u117 Z2745 117),Z7025,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4244 u87 87) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5286 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2004,Z5834,Z2004,Z2004⟩,⟨(R u121 Z2936 121),(R Z7538 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4480 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1296,(R Z5394 u124 124),Z1296,Z1296⟩,⟨(R Z2316 u46 46),Z6286,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3263 u125 125),(R Z7725 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z619,(R Z5062 u87 87),Z619,Z619⟩,⟨(R u30 Z1505 30),(R Z5529 u124 124),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2660,(R Z6654 u44 44),Z2660,Z2660⟩,Z3577⟩,⟨⟨(R u65 Z854 65),(R Z5164 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z5702 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),Z7107,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4276 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R Z5317 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u121 Z2981 121),(R Z7617 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z387,Z4536,Z387,Z387⟩,⟨(R Z1340 u94 94),Z5426,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u48 Z2403 48),Z6354,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,(R Z7789 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z680 78),Z5083,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u79 Z1595 79),(R Z5551 u107 107),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2691,Z6781,Z2691,Z2691⟩,Z3644⟩,⟨⟨Z916,(R Z5194 u87 87),Z916,Z916⟩,⟨Z1865,(R Z5729 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2833 117),Z7232,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R (R Z5225 u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R (R Z5776 u106 106) u124 124),Z1937,Z1937⟩,⟨Z2897,(R Z7418 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),Z4340,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1224,Z5355,Z1224,Z1224⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R (R Z3078 u44 44) u64 64),Z7667,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z469,(R Z4620 u107 107),Z469,Z469⟩,⟨Z1393,(R (R Z5470 u106 106) u124 124),Z1393,Z1393⟩,⟨Z2507,Z6470,Z2507,Z2507⟩,⟨Z3427,(R (R Z7833 u44 44) u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z742 79),(R Z5112 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1703 65),(R Z5653 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2728 53),(R Z6945 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3712⟩⟩,⟨⟨⟨Z35,(R Z4190 u87 87),Z35,Z35⟩,⟨Z1023,(R Z5262 u87 87),Z1023,Z1023⟩,⟨Z1973,(R (R Z5808 u107 107) u124 124),Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R (R Z7479 u44 44) u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z277,Z4398,Z277,Z277⟩,⟨(R u121 Z1270 121),(R Z5376 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6186,Z2207,Z2207⟩,⟨Z3237,(R Z7687 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z563 4),(R Z4700 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5499,Z1447,Z1447⟩,⟨Z2609,Z6590,Z2609,Z2609⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5147,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1765,(R Z5679 u107 107),Z1765,Z1765⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7029 u44 44),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4258,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1090 30),(R Z5298 u87 87),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2010,Z5856,Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R (R Z7563 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4491,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u30 Z1305 30),(R Z5405 u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2330,Z6305,Z2330,Z2330⟩,⟨Z3321,(R (R Z7729 u46 46) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5067 u87 87),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1554 32),Z5536,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2665,Z6666,Z2665,Z2665⟩,Z3591⟩,⟨⟨Z885,Z5171,Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z5709 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R Z7127 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4290,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z5323,Z1135,Z1135⟩,⟨(R u48 Z2044 48),Z6002,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3002 57),(R Z7624 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4552,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5444 u106 106),Z1346,Z1346⟩,⟨(R u48 Z2409 48),(R Z6382 u44 44),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R Z7796 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z689 78),Z5088,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5556 u107 107) u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2698,(R Z6824 u44 44),Z2698,Z2698⟩,Z3671⟩,⟨⟨Z935,(R Z5200 u87 87),Z935,Z935⟩,⟨(R u53 Z1885 53),(R Z5744 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),Z7259,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5230 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),(R Z5782 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2902,(R Z7429 u44 44),Z2902,Z2902⟩⟩,⟨⟨Z225,Z4352,Z225,Z225⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5360 u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2100 57),Z6114,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3196 126),(R Z7674 u46 46),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z493,Z4634,Z493,Z493⟩,⟨(R u32 Z1401 32),(R Z5476 u107 107),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6487,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3445,(R Z7837 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z746 79),(R Z5129 u107 107),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1726,(R Z5660 u124 124),Z1726,Z1726⟩,⟨(R u53 Z2735 53),Z6979,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4200 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5269 u87 87) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R (R Z5815 u107 107) u124 124),Z1977,Z1977⟩,⟨(R u57 Z2926 57),(R Z7488 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4410 u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1277 121),(R Z5381 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2215,Z6210,Z2215,Z2215⟩,⟨Z3245,(R Z7704 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z581 68),Z4718,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,(R Z5507 u124 124),Z1484,Z1484⟩,⟨Z2634,(R Z6610 u44 44),Z2634,Z2634⟩,Z3538⟩,⟨⟨(R u1 Z814 1),(R Z5152 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z5686,Z1797,Z1797⟩,⟨(R u53 Z2759 53),(R Z7036 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4266,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R Z5303 u87 87),Z1105,Z1105⟩,⟨Z2016,(R Z5867 u124 124),Z2016,Z2016⟩,⟨(R u57 Z2948 57),Z7575,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4504 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z5411,Z1328,Z1328⟩,⟨(R Z2346 u125 125),Z6322,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3335,(R Z7775 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z633 78),Z5073,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1560 32),Z5541,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2670,(R Z6677 u44 44),Z2670,Z2670⟩,Z3613⟩,⟨⟨Z897,Z5182,Z897,Z897⟩,⟨(R u68 Z1853 68),(R Z5716 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2809 53),Z7160,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4296,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1152,Z5329,Z1152,Z1152⟩,⟨Z2057,Z6018,Z2057,Z2057⟩,⟨(R u57 Z3012 57),(R Z7632 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4568 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,Z5449,Z1363,Z1363⟩,⟨Z2418,Z6402,Z2418,Z2418⟩,⟨Z3384,(R Z7810 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5094,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 Z1614 32),Z5562,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2713 u124 124),Z6831,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3677⟩,⟨⟨Z943,(R Z5208 u87 87),Z943,Z943⟩,⟨(R u117 Z1903 117),(R Z5751 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R Z7277 u64 64),Z2878,Z2878⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5248 u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,(R Z5790 u107 107),Z1959,Z1959⟩,⟨Z2906,(R Z7439 u44 44),Z2906,Z2906⟩⟩,⟨⟨Z251,Z4368,Z251,Z251⟩,⟨(R u57 Z1239 57),Z5365,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6134,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (R Z7678 u44 44) u46 46),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u79 Z531 79),Z4676,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1418,Z5482,Z1418,Z1418⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6513 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R (R Z7843 u44 44) u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z750 79),Z5134,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1741,(R Z5666 u106 106),Z1741,Z1741⟩,⟨(R u117 Z2740 117),(R Z7005 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4224 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5277 u87 87) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,Z5828,Z1986,Z1986⟩,⟨(R u121 Z2930 121),(R Z7511 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4472,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5389 u107 107),Z1288,Z1288⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6250,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R Z3258 u125 125),Z7720,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u68 Z590 68),(R Z5057 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5524,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2646,(R Z6626 u64 64),Z2646,Z2646⟩,Z3550⟩,⟨⟨(R u65 Z843 65),(R Z5157 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),Z5697,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u117 Z2781 117) 126),(R Z7077 u44 44),(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4271,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1118,(R (R Z5311 u87 87) u124 124),Z1118,Z1118⟩,⟨Z2026,Z5962,Z2026,Z2026⟩,⟨(R u57 Z2955 57),Z7599,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4512,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1336 u94 94),Z5419,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6338,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3351,Z7785,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z639 79),(R Z5078 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,(R Z5546 u106 106),Z1568,Z1568⟩,⟨Z2678,(R (R Z6686 u44 44) u64 64),Z2678,Z2678⟩,Z3635⟩,⟨⟨Z911,(R Z5187 u124 124),Z911,Z911⟩,⟨(R u68 Z1860 68),(R (R Z5722 u107 107) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R Z7198 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4303 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1184 32),Z5334,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2066,Z6050,Z2066,Z2066⟩,⟨(R u121 Z3036 121),(R Z7638 u44 44),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4580 u106 106) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5458,Z1373,Z1373⟩,⟨(R u79 Z2447 79),Z6426,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3413,Z7821,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z733 79),Z5101,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1623 32),Z5573,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2717 u124 124),Z6871,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3689⟩,⟨⟨(R Z966 u87 87),(R Z5214 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1911 117),(R (R Z5760 u106 106) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2883 u64 64),(R (R Z7286 u44 44) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27981 ok27981)
