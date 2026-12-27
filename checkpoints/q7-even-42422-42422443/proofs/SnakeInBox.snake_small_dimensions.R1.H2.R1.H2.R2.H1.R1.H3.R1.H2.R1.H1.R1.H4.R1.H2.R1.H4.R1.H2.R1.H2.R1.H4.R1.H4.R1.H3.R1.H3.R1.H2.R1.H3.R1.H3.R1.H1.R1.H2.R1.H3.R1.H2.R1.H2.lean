import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 114362497499206) (lf 90117)) (node (lf 1384489) (lf 9150422824656682041388) (lf 1384489) (lf 1384489)) (node (lf 52232238784527) (lf 124805710135316) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056431) (lf 855775192826560532) (lf 2056431) (lf 2056431))) (node (node (lf 1253509) (lf 810742499852582956) (lf 1253509) (lf 1253509)) (node (lf 11142328850567661961254) (lf 981883681256456244) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 119311441748119) (lf 16845766704) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 101165136543766) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 136348368306230) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750364184) (lf 963872580610670650) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332690034767) (lf 6124994649384040972300) (lf 53332690034767) (lf 53332690034767)) (node (lf 25502318684) (lf 999887084515196960) (lf 25502318684) (lf 25502318684))) (node (node (lf 4228128795) (lf 125353386082400) (lf 4228128795) (lf 4228128795)) (node (lf 11953940559313576148996) (lf 1080981565830070358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 720654009731645454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 122056931524646) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204359) (lf 3539303) (lf 122060286967896) (lf 1204359)) (node (lf 12416524453) (lf 8855419034664868462636) (lf 12416524453) (lf 12416524453)) (node (lf 7584096337) (lf 1022435872735952918) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 491540) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 1035922481355735084) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833297) (lf 9150620987438333214772) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 1859644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 114359276273686) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 1080966174210916410) (lf 5838675991) (lf 5838675991)) (node (lf 11584834534455804051482) (lf 8855419042361449857082) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376054863) (lf 7010510422517748121612) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443547838) (lf 122056528871456) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6375858199) (lf 1035953267681312868) (lf 6375858199) (lf 6375858199)) (node (lf 8486466154191170060422) (lf 8855473103149164445786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 792711603769704462) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 120958090969136) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3506545) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 9372026947921477763116) (lf 12550758539) (lf 12550758539)) (node (lf 1794259) (lf 1022413883174158368) (lf 1794259) (lf 1794259)) (node (lf 1657386792661942320) (lf 7674539171474529533974) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 139279) (lf 98965106982964) (lf 139279) (lf 139279)) (node (lf 33538930286643) (lf 6443089974) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 1022439175163199568) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 7674638252865355120666) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 126452897726542) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 108861046964236) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 999889283538452516) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 1117024658043895920) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 8855473108646722584676) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 8117423154432903200782) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162439) (lf 972881979022753852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204805) (lf 3391869) (lf 204805) (lf 204805)) (node (lf 97318390243469) (lf 8412553066105004310580) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184308434) (lf 1022413883576811558) (lf 134155184308434) (lf 134155184308434)) (node (lf 958547) (lf 8117306065240637866006) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 8926117942) (lf 5436088337) (lf 5436088337)) (node (lf 1098979476296319140) (lf 1144034160575987766) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066955) (lf 15571116136) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905775456473) (lf 6789149504627947126816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 119855693693018) (lf 12550627467) (lf 12550627467)) (node (lf 12416589985) (lf 139646433230926) (lf 12416589985) (lf 12416589985)) (node (lf 57731139018789) (lf 675618013457858574) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522847) (lf 8560118003799113007142) (lf 3522847) (lf 3522847))) (node (node (lf 125906229469349) (lf 837764092583657516) (lf 125906229469349) (lf 125906229469349)) (node (lf 6241787979) (lf 1022431474018287628) (lf 6241787979) (lf 6241787979)) (node (lf 9150634525732254580904) (lf 999881586956746772) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408215) (lf 15570108476) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 122059079008326) (lf 155655)) (node (lf 7046766631) (lf 94564443078700) (lf 7046766631) (lf 7046766631)) (node (lf 100949364581849158054887438) (lf 124807857881108) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859755) (lf 936845484885409812) (lf 1859755) (lf 1859755))) (node (node (lf 1384593) (lf 837764097616855084) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 9150566944242804670516) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 1022435875017654328) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 972859988790181910) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 102263641718842) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 1035930175722340410) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 7674539165976971395084) (lf 69825498701911) (lf 69825498701911)) (node (lf 208914994659388) (lf 104464342564896) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6375612439) (lf 131948912312325) (lf 6375612439) (lf 6375612439)) (node (lf 15369576645) (lf 9150611998930776129622) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777095) (lf 8191075022739054264334) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 8191183127821809025072) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335435) (lf 3359083) (lf 127558247841886) (lf 1335435)) (node (lf 15637881001) (lf 1035922479141093420) (lf 15637881001) (lf 15637881001)) (node (lf 16107839688) (lf 1022405086678351898) (lf 16107839688) (lf 16107839688)) (node (lf 909415) (lf 936856480001851412) (lf 909415) (lf 909415))) (node (node (lf 13624270987) (lf 1144008872278605868) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1022431477776384068) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 8560280124589605617686) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546404981246148614) (lf 1144016568860000314) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 1035930175722487866) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790294) (lf 7674638245168773726220) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227907) (lf 8191102056431446442020) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613844475918) (lf 1117018060974129252) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4899528773) (lf 9372026973210245202010) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 96766553096206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473723) (lf 972878680487854136) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 963869282075590708) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 1022438072430329888) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 6493974572352735019030) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 79174434898054) (lf 1035926877187244037) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286629) (lf 136347495546934) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117012018962432152) (lf 15235416144) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783975) (lf 999883785980313626) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 136348502523982) (lf 5973155865) (lf 5973155865)) (node (lf 516155) (lf 1080981565829988430) (lf 516155) (lf 516155)) (node (lf 12986944728738600517712) (lf 122055186694156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260685) (lf 108862657576996) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 1144050653250650119) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 9372026978707803340900) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 108861181181966) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391821) (lf 13153894460) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 9371783757939645825076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1022425978204897318) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 7231871356900223533078) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 6442893317) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 136347495694390) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 6124958620587021942796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 8560036935707285307424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983751221386) (lf 1026940570868416602) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752126112) (lf 1080990361923141710) (lf 12752126112) (lf 12752126112)) (node (lf 134706081112293) (lf 8117243010447808053262) (lf 134706081112293) (lf 134706081112293)) (node (lf 3277089) (lf 891803990382575654) (lf 3277089) (lf 3277089))) (node (node (lf 8412526037914533249156) (lf 94564442882092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6241738765) (lf 15234859020) (lf 6241738765) (lf 6241738765)) (node (lf 909387) (lf 828750296124751892) (lf 909387) (lf 909387)) (node (lf 3211609) (lf 120959030493246) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 118761215164496) (lf 286731)) (node (lf 3825606697) (lf 1116987273641574444) (lf 3825606697) (lf 3825606697)) (node (lf 6510223439) (lf 127558583386132) (lf 6510223439) (lf 6510223439)) (node (lf 9224444023323630321834) (lf 972878680487821332) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646761) (lf 981879285692973100) (lf 1646761) (lf 1646761)) (node (lf 7583703081) (lf 1080962874132398132) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631447) (lf 124807723647036) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 8117423158830949711894) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618670227) (lf 102261024309253) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136901614280857) (lf 963872581281824826) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523620447) (lf 6789122472035066576908) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884563509310) (lf 108862389141536) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127759) (lf 136348368306272) (lf 1812127759) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 9372062999808240975958) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 738668408241160206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359031) (lf 11811651632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 8486529189186280128556) (lf 3959791659) (lf 3959791659)) (node (lf 131955422724240) (lf 1022425977399590938) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175194343) (lf 13959299092) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 837768495663366196) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 102261024309302) (lf 3691405331) (lf 3691405331)) (node (lf 12691900407449987498056) (lf 1022431477910601798) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147495) (lf 720660606801412122) (lf 8121147495) (lf 8121147495))) (node (node (lf 117657945956486) (lf 119855693643854) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126004372998013082) (lf 8486529196882861523002) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17047478486) (lf 7674674273965792755724) (lf 17047478486) (lf 17047478486)) (node (lf 3482023) (lf 828752495416639524) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 1080990363332509798) (lf 6509830161) (lf 6509830161)) (node (lf 5436416069) (lf 1117018059967332448) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 8191183109130111352846) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244349) (lf 107764488110136) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 1035926877187260468) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832836819) (lf 1022408385884373028) (lf 14832836819) (lf 14832836819)) (node (lf 1085498367919587536) (lf 7231844335302459260950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140973581) (lf 1116991671687872517) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 1035945568885194806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765570287955625001034) (lf 1130525566756962392) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2039929) (lf 108861986488346) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 1026938371710943318) (lf 12416458905) (lf 12416458905)) (node (lf 8523341879) (lf 1035947767908483150) (lf 8523341879) (lf 8523341879)) (node (lf 12986944727638820388896) (lf 855761998686879758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227925) (lf 122056797306916) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 810742496161595436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 9372063008604333998182) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 8191345238716696985614) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408207) (lf 13288128572) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 1062944631225090188) (lf 1116991671688085556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1044959919260631078) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 91269531746326) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14026940557) (lf 126450682740741) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 1117018059967332406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 7674485122781442850828) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 96767761055776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14832377997) (lf 1080983766396960858) (lf 14832377997) (lf 14832377997)) (node (lf 4765294659) (lf 1144050653250650190) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 6493947546356924235790) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 8117423167627042734118) (lf 3309861) (lf 3309861))) (node (node (lf 3691323431) (lf 1144008871808253996) (lf 3691323431) (lf 3691323431)) (node (lf 6241689613) (lf 1022405085873045518) (lf 6241689613) (lf 6241689613)) (node (lf 614443) (lf 999887084514967572) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 7969930296323065118788) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 122059750096976) (lf 1138821)) (node (lf 11879653543) (lf 9150548925446248644652) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 1022405086409916438) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302001836) (lf 114354578489364) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1812045835) (lf 1026915281966759980) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 8855464075059188760628) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 138003473989692) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 8191237156723686408214) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243022085866012676) (lf 1026922978682372154) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 7674584201973245181964) (lf 69825364451407) (lf 69825364451407)) (node (lf 140204310257855) (lf 8560262115688654241824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375563279) (lf 139646433230855) (lf 6375563279) (lf 6375563279)) (node (lf 127008023060679) (lf 1144034160576036954) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 7674593210272011567118) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 108863462883376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 8855473077860397006892) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 1044959918455324698) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 15570108436) (lf 1974385) (lf 1974385))) (node (node (lf 11610988683) (lf 981883680853491719) (lf 11610988683) (lf 11610988683)) (node (lf 12550824099) (lf 1116994970222805046) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987383320) (lf 15235334214) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800663) (lf 8191075029336124031002) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 9060483150) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 9150620990736868098106) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051105) (lf 9395732492) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178761) (lf 855774093315112996) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1144040757645852677) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 1144040757645852768) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 990869989521588238) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3473785) (lf 204807) (lf 204807)) (node (lf 11068316684945203691532) (lf 837768491972378676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16443449541) (lf 1022435873675477028) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367650955440) (lf 8191075027137100775446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214731789) (lf 1144013270325116980) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025317) (lf 1026940568519524406) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765570287405265141786) (lf 16846127196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 13872496543863466164312) (lf 120956614574106) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1117010363385823237) (lf 1269787) (lf 1269787)) (node (lf 17047216314) (lf 125351037239374) (lf 17047216314) (lf 17047216314)) (node (lf 1892579) (lf 5682272792713718054926) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 8560081975002093977638) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565667) (lf 8412526040109193527340) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521091) (lf 1022408384273760268) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803241) (lf 720658405899026452) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539279) (lf 14496235580) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 4228259879) (lf 8412679166894570913844) (lf 4228259879) (lf 4228259879)) (node (lf 103367511432038939215052822) (lf 936845486160740400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007251) (lf 8191147084731138834454) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 131950321729590) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136281) (lf 1144040757645852726) (lf 66524279136281) (lf 66524279136281)) (node (lf 794717) (lf 882782497342128140) (lf 794717) (lf 794717)) (node (lf 1121530463204868280) (lf 8560118000500578123808) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14765211788) (lf 1144034160575987719) (lf 14765211788) (lf 14765211788)) (node (lf 14161600707) (lf 9150566962934502342742) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 8191048001141289992206) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 8191291208715307974694) (lf 3408175) (lf 3408175))) (node (node (lf 1035920284480454790) (lf 837764095133827116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1495245658788495372) (lf 15234875406) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 2056429) (lf 990882084149297172) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 120959433146436) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 118760544075846) (lf 155653)) (node (lf 2751782949) (lf 9371783753541599313964) (lf 2751782949) (lf 2751782949)) (node (lf 43435743043599) (lf 124806918242324) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958091) (lf 882796790993436692) (lf 1958091) (lf 1958091))) (node (node (lf 1384581) (lf 810742499986800684) (lf 1384581) (lf 1384581)) (node (lf 11142328850567661961230) (lf 8412697181293080428596) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 122610110881991) (lf 124806918275128) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 855766396733718550) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 136347495350279) (lf 5570207763) (lf 5570207763)) (node (lf 94300641405253634983526424) (lf 981886979388588090) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701915) (lf 7674521151578461880332) (lf 69825498701915) (lf 69825498701915)) (node (lf 25502318652) (lf 10737909792) (lf 25502318652) (lf 25502318652))) (node (node (lf 6375612443) (lf 126450683084805) (lf 6375612443) (lf 6375612443)) (node (lf 13490495683) (lf 1117010363385905238) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798918) (lf 7010483402019495477262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 127554489745446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3228009) (lf 127557845188696) (lf 1335431)) (node (lf 15637749925) (lf 9150566939844758159404) (lf 15637749925) (lf 15637749925)) (node (lf 7583965201) (lf 1044959918186889238) (lf 7583965201) (lf 7583965201)) (node (lf 925807) (lf 936853181466918932) (lf 925807) (lf 925807))) (node (node (lf 13624254603) (lf 1080958477495304236) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 9371981916323250487348) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 2056252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2040053) (lf 8191327228716233981974) (lf 2040053) (lf 2040053))) (node (node (lf 3691175955) (lf 1116994971095728186) (lf 3691175955) (lf 3691175955)) (node (lf 11584834534455803985946) (lf 9150566947541339553850) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8523604055) (lf 7231871351402665394188) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 127554087092256) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375858191) (lf 1080989263820882020) (lf 6375858191) (lf 6375858191)) (node (lf 1035945575462789254) (lf 9150621008329054142554) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243913) (lf 7305703364793423233038) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 122057602613296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (node (lf 837764100167843978) (lf 9372062976718496792620) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728707) (lf 1022425977802244128) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 8117261029244364079126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301739535) (lf 1026919680013271092) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 125351037091894) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043033) (lf 1130525566220091472) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114800375) (lf 96767358402586) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 131950321729614) (lf 5972893717) (lf 5972893717)) (node (lf 4228341815) (lf 981902372551442510) (lf 4228341815) (lf 4228341815)) (node (lf 53332555800609) (lf 114358605185036) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 11006345252) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 1144046255673950320) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 9150621013826612281444) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 8191210130727875624974) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260743) (lf 990896377800671292) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335877) (lf 3416479) (lf 335877) (lf 335877)) (node (lf 130304007577765) (lf 8486340042399976734772) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154915823812) (lf 1022418281623388198) (lf 134154915823812) (lf 134154915823812)) (node (lf 958515) (lf 90170020102166) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 9060335670) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751396) (lf 125351037239350) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066907) (lf 16846225512) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456441) (lf 7010510433512864399392) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111115) (lf 119853210615815) (lf 14698111115) (lf 14698111115)) (node (lf 104465954111648) (lf 1035953265466703950) (lf 104465954111648) (lf 104465954111648)) (node (lf 13134604255219359170628) (lf 7010438366023221690382) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178785) (lf 101166210285606) (lf 3178785) (lf 3178785))) (node (node (lf 125906229502117) (lf 94563234922540) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436432397) (lf 1022435872064864268) (lf 5436432397) (lf 5436432397)) (node (lf 9150666052579047833768) (lf 10066509844) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424599) (lf 108864402407486) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3375461) (lf 127556637229126) (lf 286727)) (node (lf 3288670245) (lf 1026915279751987244) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465358) (lf 124808529051668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056395) (lf 999895880608120852) (lf 2056395) (lf 2056395))) (node (node (lf 1646737) (lf 94566926106668) (lf 1646737) (lf 1646737)) (node (lf 3288703017) (lf 9371927873127721943092) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 1130525564609478712) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 990874387568099350) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 963872583899070522) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1080966172667134010) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 84671790792716) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 7674728328156437577760) (lf 2089087) (lf 2089087))) (node (node (lf 4228128783) (lf 131950321729632) (lf 4228128783) (lf 4228128783)) (node (lf 1026930679425286276) (lf 8855473100950141190230) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 87970459942926) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 8560118009296671146032) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 1080958476085887020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027391120) (lf 1022418280818081818) (lf 14027391120) (lf 14027391120)) (node (lf 8523735119) (lf 1044942872669356052) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 1144008872412823596) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 102259816349750) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1044959921273897028) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007221) (lf 120956346138646) (lf 2007221) (lf 2007221))) (node (node (lf 83573018345606) (lf 1144016568389681159) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911211163) (lf 1080966172667281466) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967062742) (lf 8191147079233580695564) (lf 14967062742) (lf 14967062742)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675))) (node (node (lf 10551960982613441822734) (lf 1144039658604183652) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5436416071) (lf 9372063002007264231514) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 828740400788733966) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 990893079265771576) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 981883680853508148) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134419) (lf 1044959918857977888) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 6789122477532624715798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9664848006) (lf 1035926879268028468) (lf 9664848006) (lf 9664848006)) (node (lf 33538930286613) (lf 981902372551442486) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 16846028880) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 10335256602) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 139647037456462) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 1117010363385823310) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600517664) (lf 127552744914956) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293453) (lf 114360215797796) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1144050653854679160) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 9372063007504822370404) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915945) (lf 8117504219226196017166) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457357) (lf 936857579513495612) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 981883680853704756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106587207) (lf 1022431475763118118) (lf 48934106587207) (lf 48934106587207)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 6442893319) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 139646433230902) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 6493893502061884063756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 91270202834976) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805797005) (lf 1035947767908483077) (lf 10805797005) (lf 10805797005)) (node (lf 104465954111648) (lf 1117019159478976590) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132933) (lf 8191029986742780477454) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 999890383050080294) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113556504708) (lf 1026915279751790636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6241787973) (lf 16845471756) (lf 6241787973) (lf 6241787973)) (node (lf 909355) (lf 882793492458504212) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 122058542137406) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 8191345275000580702288) (lf 286739)) (node (lf 7046832169) (lf 1144008871808450604) (lf 7046832169) (lf 7046832169)) (node (lf 7583965263) (lf 1859604) (lf 7583965263) (lf 7583965263)) (node (lf 16175177957) (lf 990893079265738772) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767374980) (lf 94564442800133) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 1116991671688233012) (lf 7583703057) (lf 7583703057)) (node (lf 118211661586583) (lf 124807857881148) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 8191210135125922136086) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 102261024309255) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622825) (lf 8412679170193105797178) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938767) (lf 7674566187574735667212) (lf 52232909938767) (lf 52232909938767)) (node (lf 1720444884026638398) (lf 7969930276531855818784) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228079639) (lf 136347495694343) (lf 4228079639) (lf 4228079639)) (node (lf 98531217785703672605851654) (lf 1026940568519573594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 7674584203072756809742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 104465416306736) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 8855464070661142249516) (lf 352291) (lf 352291)) (node (lf 131955422724240) (lf 1022431474957811738) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114734831) (lf 14496235540) (lf 17114734831) (lf 17114734831))) (node (node (lf 3020038157) (lf 98964972617780) (lf 3020038157) (lf 3020038157)) (node (lf 12550840499) (lf 1026922976333217846) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 1022435875957178438) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 7010483408616565243930) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657878806662) (lf 119855827861582) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126002723126591642) (lf 9150611983537613340730) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943790294) (lf 101164465455116) (lf 139652943790294) (lf 139652943790294)) (node (lf 3514795) (lf 7674674287159932289060) (lf 3514795) (lf 3514795))) (node (node (lf 1297089471455625232) (lf 1080990363466727526) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 1144039658134208608) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 101164599672846) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277117) (lf 108863999754296) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 1080962874132054068) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564352197) (lf 1022418281489170468) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587504) (lf 7674566193072293806102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731791) (lf 1116991672560844852) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 1080981565829988406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765570287955625000986) (lf 1044959922616074328) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 66528440295481) (lf 114359544709146) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14563942553) (lf 1035945568885194757) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 1080983764853276750) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 936826793187508238) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 127554355527716) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 7896017206044386557996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 647243) (lf 9372063014101892137072) (lf 647243) (lf 647243)) (node (lf 136904835899593) (lf 120955809267726) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440975) (lf 990906273405468732) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 1144013269854961716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 15235072038) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 792716001816215574) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 126452763508790) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1144039658134208566) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 78074720927756) (lf 6510321755) (lf 6510321755)) (node (lf 1121531563521802424) (lf 7231952427191074488352) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10738679948) (lf 1117012562409111559) (lf 10738679948) (lf 10738679948)) (node (lf 13356277955) (lf 981902372954128470) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 7010456380421731205134) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 8191210143922015158310) (lf 3375405) (lf 3375405))) (node (node (lf 6912532515) (lf 837764093925867564) (lf 6912532515) (lf 6912532515)) (node (lf 1495245659191197764) (lf 855762001170251790) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 1630363544824922154) (lf 10737680404) (lf 1630363544824922154) (lf 1630363544824922154)) (node (lf 3391835) (lf 8560226106682844512324) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 127557308317776) (lf 1204357)) (node (lf 12416524455) (lf 981879283209945132) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412305) (lf 1022418280549646358) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 118753161871380) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 1026915282100977708) (lf 5033271307) (lf 5033271307)) (node (lf 132503030833321) (lf 9150611980239078457396) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 138003608223804) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 107762206408726) (lf 958565) (lf 958565))) (node (node (lf 1243022086067363844) (lf 1035930177802911802) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638710399003) (lf 981886979791339578) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087631) (lf 8191093036038052151308) (lf 6376087631) (lf 6376087631)) (node (lf 140203773386943) (lf 118757993938976) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858203) (lf 139647037456480) (lf 6375858203) (lf 6375858203)) (node (lf 127008023044291) (lf 8855464095949909688410) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 8117315068041846112270) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 114361021104176) (lf 3211577) (lf 3211577)))) (node (node (node (lf 303109) (lf 3441009) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 9150620983040286703660) (lf 12550774955) (lf 12550774955)) (node (lf 6107586627) (lf 15234973722) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 5903651740395191353366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11611021453) (lf 981883683873701940) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 1144016568389681206) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 16845946950) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 87971265249306) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 125353251864654) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 9371981919621785370682) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 7674701295563557027852) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 936838887815741476) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1144040758115811430) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1117024657037197408) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 999877188910546958) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195205) (lf 120958627840056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335879) (lf 3187075) (lf 335879) (lf 335879)) (node (lf 97318390292645) (lf 7896044232040197341236) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443482309) (lf 1044959919126413348) (lf 16443482309) (lf 16443482309)) (node (lf 1085497268139327664) (lf 87970996813846) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288473613) (lf 1144013270459334708) (lf 3288473613) (lf 3288473613)) (node (lf 101167217918116) (lf 1035947767908483126) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610379350227) (lf 14898978910) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466164280) (lf 122056126218266) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107389979) (lf 1117010363385823239) (lf 6107389979) (lf 6107389979)) (node (lf 12819308721) (lf 126450683084878) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 5903633721598635327502) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 96768163708966) (lf 3211543) (lf 3211543))) (node (node (lf 125906229436579) (lf 8855247897879028072492) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 1022418279878557708) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579048063176) (lf 747680004065902612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244369) (lf 999920069864292412) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384583) (lf 9060139013) (lf 1384583) (lf 1384583)) (node (lf 3288653839) (lf 8855401024664405458996) (lf 3288653839) (lf 3288653839)) (node (lf 103367511432038389123694614) (lf 1022431476434206768) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 8560081966206000955414) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 131948911968263) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 1117024657037197366) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810651) (lf 936825693675880460) (lf 1810651) (lf 1810651)) (node (lf 2089211) (lf 101165807632416) (lf 2089211) (lf 2089211))) (node (node (lf 14765260940) (lf 1144034161180262490) (lf 14765260940) (lf 14765260940)) (node (lf 14161633475) (lf 9371927891819419615318) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 84671925010446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 114360350015526) (lf 3440943) (lf 3440943))) (node (node (lf 1035920284480454790) (lf 8412553061706957799468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1495245659191148556) (lf 16845488142) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 1941707) (lf 999889283538255892) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 122058944790596) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 8191345269503022563398) (lf 548869)) (node (lf 3288670247) (lf 963864884029276204) (lf 3288670247) (lf 3288670247)) (node (lf 52232104501263) (lf 15234203668) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958059) (lf 999890383049900052) (lf 1958059) (lf 1958059))) (node (node (lf 1646725) (lf 94566925910060) (lf 1646725) (lf 1646725)) (node (lf 11142328850567661928462) (lf 8486484157588052852788) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 135804653084887) (lf 1022425979412856888) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 891795194289553430) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 139646903238710) (lf 1812127763) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 102261024473146) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338139) (lf 8191029985643268849676) (lf 6510338139) (lf 6510338139)) (node (lf 208914994659388) (lf 8117423164328507850784) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 2214780943) (lf 126452763508832) (lf 2214780943) (lf 2214780943)) (node (lf 125907571876035) (lf 1144031961552781398) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 7674566188674247294990) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 828759092486406192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3260777) (lf 122060555403356) (lf 1597575)) (node (lf 12416589993) (lf 9371927868729675431980) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192777) (lf 15234940950) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 12751192084) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 1116987274514333740) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 9150666023434607001652) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 15235268670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114357) (lf 118757322850326) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659603) (lf 1116994971229945914) (lf 5838659603) (lf 5838659603)) (node (lf 11584825526706189451290) (lf 9371927876426256826426) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8523604047) (lf 91268860657676) (lf 8523604047) (lf 8523604047)) (node (lf 9408965512754617893054) (lf 747687702123823140) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613844508694) (lf 1080989263955099748) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1035945575395639430) (lf 9371981937213971415130) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 7674638246268285353998) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 127555160834096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 837768490630168628) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1022431475360464928) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 8191048005539336503318) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647183) (lf 1026919677798285319) (lf 647183) (lf 647183)) (node (lf 33538661834773) (lf 126450682937398) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885001) (lf 1044959922079203408) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 101165404979226) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 131950455947342) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 117654187327566) (lf 4228341815) (lf 4228341815)) (node (lf 53332555735073) (lf 118756651761676) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 104464611000356) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1144046255808168048) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 9371981942711529554020) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404873) (lf 104463134605326) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 12751192124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598021) (lf 3441021) (lf 598021) (lf 598021)) (node (lf 130304007577741) (lf 8855274923874838855732) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184259268) (lf 1022421580158320678) (lf 134155184259268) (lf 134155184259268)) (node (lf 974947) (lf 6494001593950499291158) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 117656670355510) (lf 9731956877) (lf 9731956877)) (node (lf 134152768102564) (lf 126450683084854) (lf 134152768102564) (lf 134152768102564)) (node (lf 122610245001371) (lf 5903597691702104670220) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775325369) (lf 7231871362397781671968) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 119855827910746) (lf 14698373275) (lf 14698373275)) (node (lf 12752191664) (lf 1080989262411497550) (lf 12752191664) (lf 12752191664)) (node (lf 13134604255219359170596) (lf 7305586271203111387150) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3211553) (lf 855775192826740774) (lf 3211553) (lf 3211553))) (node (node (lf 6641602578041397330052) (lf 963864884029079596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6241738821) (lf 1130525561656688652) (lf 6241738821) (lf 6241738821)) (node (lf 9150666052578913616040) (lf 10334978068) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473751) (lf 114361960628286) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 8191327260602071187536) (lf 548871)) (node (lf 3825541157) (lf 1035922479140945964) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644899552838074382) (lf 124809065988116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056363) (lf 11811553300) (lf 2056363) (lf 2056363))) (node (node (lf 1384601) (lf 94567060324396) (lf 1384601) (lf 1384601)) (node (lf 3288702993) (lf 1026919677798645812) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415255) (lf 1044959920468590648) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 999881586957058070) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 981886982274367546) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 1116994970222968890) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 6125039685380314759180) (lf 69825498701903) (lf 69825498701903)) (node (lf 1720444884563640414) (lf 8560172043696106668064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375612431) (lf 131950455947360) (lf 6375612431) (lf 6375612431)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 6125057700878335901710) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 101166881374256) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1116987273641721900) (lf 1400875) (lf 1400875)) (node (lf 131955422724240) (lf 137999044542490) (lf 131955422724240) (lf 131955422724240)) (node (lf 1040495) (lf 13153894420) (lf 1040495) (lf 1040495))) (node (node (lf 13624369291) (lf 98964972421172) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 963872580610506806) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 15235317828) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 122055857782806) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 1144016568994218042) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 1116994970223116346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139652943790294) (lf 96766418878476) (lf 139652943790294) (lf 139652943790294)) (node (lf 3285391) (lf 8191147092427720228900) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1144039658738401380) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 1035953265466703968) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 7674674275065304383502) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 12348522552) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 98962489393204) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569923) (lf 15235022880) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 720658407778156566) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9597698182) (lf 1035926879402246196) (lf 9597698182) (lf 9597698182)) (node (lf 31339638464533) (lf 117654187327542) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278171) (lf 1022438076188426328) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 8191210137324945391642) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 981902375437156438) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1144031961552699470) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600452128) (lf 675618010907705358) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178773) (lf 118758262374436) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 810742494550982700) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 9150666050922397696102) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 114358739402766) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490125) (lf 972886377069330492) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 98962489589812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 1022435873809694758) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 7674593214670058078230) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 9060483126) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 1035953265466703926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 6789041407241773760524) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 7674638256163890004000) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14832378011) (lf 1035947770123173978) (lf 14832378011) (lf 14832378011)) (node (lf 12349472928) (lf 1117024657037197390) (lf 12349472928) (lf 12349472928)) (node (lf 130307766132901) (lf 82472901722126) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 11140562982) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113757855876) (lf 1080958476085542956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436383245) (lf 1022399588314824718) (lf 5436383245) (lf 5436383245)) (node (lf 811083) (lf 936836688792256532) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 127556100358206) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 8560280156475442823248) (lf 548883)) (node (lf 7046897705) (lf 963864884700430380) (lf 7046897705) (lf 7046897705)) (node (lf 5436465169) (lf 2056212) (lf 5436465169) (lf 5436465169)) (node (lf 16175177901) (lf 12348489748) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 94566926254124) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 1144013269855109172) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 124808529051708) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 104463671476246) (lf 991349) (lf 991349))) (node (node (lf 1243006692703223812) (lf 102263641866298) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622809) (lf 8486466146488078221370) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 87970325725196) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884494345342271550) (lf 8560226086891635212320) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6375563287) (lf 136348502524000) (lf 6375563287) (lf 6375563287)) (node (lf 98531217821732469624815622) (lf 1080983764853325914) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 90169483231246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 483371) (lf 9150611975841031946284) (lf 483371) (lf 483371)) (node (lf 1728595) (lf 1022435873004388378) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 14764703764) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652990688889487364) (lf 98965106835508) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 1035930175722176566) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498008) (lf 1022439174492110918) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 6443089925) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 9371972912422530613306) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690051161) (lf 855760899175579660) (lf 53332690051161) (lf 53332690051161)) (node (lf 3547567) (lf 8117396144929766834212) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 1117019159478976517) (lf 1319065) (lf 1319065)) (node (lf 7047028805) (lf 1080990361923141728) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 855761998687207438) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309885) (lf 8191291218610912624696) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508964) (lf 1116991671687888948) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14832787653) (lf 124805576097828) (lf 14832787653) (lf 14832787653)) (node (lf 8892402629997261095088) (lf 7969714098252183502870) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473615) (lf 1116991671687872519) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1117010363385823286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765570287955624935450) (lf 15235481688) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 66528305946681) (lf 118757591285786) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139161) (lf 1035945570965700694) (lf 14564139161) (lf 14564139161)) (node (lf 1040447) (lf 1117012562409111630) (lf 1040447) (lf 1040447)) (node (lf 843875) (lf 999877188910219278) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 6789194543922755797030) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608580) (lf 8043591158634331406380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 745547) (lf 1022395190134030348) (lf 745547) (lf 745547)) (node (lf 136904835899561) (lf 122055320911886) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457359) (lf 13959299132) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 3288686631) (lf 8043744285419708792884) (lf 3288686631) (lf 3288686631)) (node (lf 103367511432038939215151174) (lf 16845684774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 7674638250666331865110) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 126452897726518) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136309) (lf 1080990361923141686) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321755) (lf 720652908340871180) (lf 6510321755) (lf 6510321755)) (node (lf 9187586568371679461560) (lf 7674674284960909033504) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14765260954) (lf 1117012563415990362) (lf 14765260954) (lf 14765260954)) (node (lf 13624713411) (lf 8412697199984778100822) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 7674539167076483022862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 104464745218086) (lf 3457325) (lf 3457325))) (node (node (lf 6912663591) (lf 7896044227642150830124) (lf 6912663591) (lf 6912663591)) (node (lf 1495239061718728716) (lf 1022431474152505358) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1958125) (lf 882795691481792532) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 114362363281476) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 8560280160873489334360) (lf 1335429)) (node (lf 15637749927) (lf 8412697176895033917484) (lf 15637749927) (lf 15637749927)) (node (lf 6510223433) (lf 137998776107030) (lf 6510223433) (lf 6510223433)) (node (lf 7584211047) (lf 120952453562388) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 1035922479140667397) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 9371972909123995729972) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 127558583386172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958517) (lf 108861718052886) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 1035930177937129530) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 8412697184591615311930) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523604059) (lf 90169349013516) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443678942) (lf 8191345248612301635616) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228046863) (lf 1035953265466703877) (lf 4228046863) (lf 4228046863)) (node (lf 963880284776317062) (lf 9150612001129799385178) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243941) (lf 8191102044336818536462) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 8560262124484747264048) (lf 3227961) (lf 3227961)))) (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 9371981911925203976236) (lf 11611234443) (lf 11611234443)) (node (lf 6107586579) (lf 16845586458) (lf 6107586579) (lf 6107586579)) (node (lf 1657386792662138960) (lf 693636810013884438) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 774698310208405636) (lf 98964972765236) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 837768498751226002) (lf 117653516173366) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711885015) (lf 1022435876628267088) (lf 16711885015) (lf 16711885015)) (node (lf 7986798679) (lf 90170288537626) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 125353386082382) (lf 5972893719) (lf 5972893719)) (node (lf 4094074925) (lf 9150666026733141884986) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 104463000387596) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 972867685371576356) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 1144040758250029158) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1144046255204073568) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 9529950222) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260741) (lf 122058139484216) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598023) (lf 3219847) (lf 598023) (lf 598023)) (node (lf 97318390292621) (lf 8043618184630142189620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269854691524) (lf 15235055652) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 974965) (lf 6125057705276382412822) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 102263507337270) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296319140) (lf 1080983764853276726) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350219) (lf 15235530846) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466033208) (lf 127553684439066) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627475) (lf 1144031962022789206) (lf 12550627475) (lf 12550627475)) (node (lf 12819308705) (lf 131948912312398) (lf 12819308705) (lf 12819308705)) (node (lf 1859747) (lf 6124994650483552600078) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 828753594928267302) (lf 3408159) (lf 3408159))) (node (node (lf 99517413531813) (lf 9150395803058917769260) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504331) (lf 124803965485068) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 855766396733407252) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260753) (lf 14764703804) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 8925921287) (lf 1646727) (lf 1646727)) (node (lf 4228259855) (lf 9150548929844295155764) (lf 4228259855) (lf 4228259855)) (node (lf 122610110882003) (lf 1044959919931719728) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 96767089967126) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 131950455947318) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 1144046255204073526) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 9395404812) (lf 1826911) (lf 1826911)) (node (lf 2056411) (lf 855771894291857440) (lf 2056411) (lf 2056411))) (node (node (lf 2214813719) (lf 125351037239301) (lf 2214813719) (lf 2214813719)) (node (lf 8338874188302428700867) (lf 1026938369496318038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 6125039686479826386958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 118758396592166) (lf 3457327) (lf 3457327))) (node (node (lf 126455112851590) (lf 8486340038001930223660) (lf 126455112851590) (lf 126455112851590)) (node (lf 52232238784583) (lf 124805307432980) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 11006148628) (lf 1941675) (lf 1941675)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 120959567364166) (lf 90119)) (node (lf 3825541159) (lf 981879282807193644) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465414) (lf 124807320944660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859787) (lf 11140382740) (lf 1859787) (lf 1859787))) (node (node (lf 1253521) (lf 94567060127788) (lf 1253521) (lf 1253521)) (node (lf 11142328850567259275278) (lf 8855419039062914973748) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 122610110881943) (lf 1022431476971077688) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 936831191234347030) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 139647037456438) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 1026922976333381690) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690001999) (lf 82472767504396) (lf 53332690001999) (lf 53332690001999)) (node (lf 25502122044) (lf 8191210140623480274976) (lf 25502122044) (lf 25502122044))) (node (node (lf 4228128791) (lf 126452897726560) (lf 4228128791) (lf 4228128791)) (node (lf 15369543875) (lf 8855464093750886432854) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 8117288046444081840142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 7969822198936891752496) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3309929) (lf 127558113624156) (lf 1204363)) (node (lf 15637815465) (lf 1026915279752134700) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298454544) (lf 16845553686) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 891820483057057812) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 1116987274648551468) (lf 11476787339) (lf 11476787339)) (node (lf 1080961228892078224) (lf 9372026952319524274228) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798001593970114710) (lf 16845881406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 8191345243114743496726) (lf 2007269) (lf 2007269))) (node (node (lf 5838921751) (lf 1144016568389681157) (lf 5838921751) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 1026922976333529146) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202699612375) (lf 792710504258076684) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 7010510435711887654948) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613844508686) (lf 1117018060839911524) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1646665) (lf 9150666044325327929434) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 8191147080333092323342) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440955) (lf 936849882932019256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 33538393350187) (lf 98961281433652) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698602707) (lf 1022435873407041568) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 84672461881366) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174434898054) (lf 1026919680147488820) (lf 79174434898054) (lf 79174434898054)) (node (lf 29140480991253) (lf 131948912164918) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711884953) (lf 13959454800) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 855768595756974106) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 136347495546887) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 1026938369496236110) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 120955675049996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 7674728330355460833316) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 1144050653720461432) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 9150666049822886068324) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404841) (lf 107761669537806) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 936856480001851452) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 9150422829054728552500) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184308420) (lf 1022424878693253158) (lf 134155184308420) (lf 134155184308420)) (node (lf 974931) (lf 747680005542428694) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 119855827861558) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 131948912312374) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 6051171644292049518604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 7674593220167616217120) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073868947) (lf 1026940570734198874) (lf 120409073868947) (lf 120409073868947)) (node (lf 12752191648) (lf 1117018059967332430) (lf 12752191648) (lf 12752191648)) (node (lf 13134604253569890156580) (lf 7674521152677973508110) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244321) (lf 882796790993616934) (lf 3244321) (lf 3244321))) (node (node (lf 8412490009117514285188) (lf 981879282806997036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5033730061) (lf 1044959917515800588) (lf 5033730061) (lf 5033730061)) (node (lf 909411) (lf 747685501624123412) (lf 909411) (lf 909411)) (node (lf 3490135) (lf 118760007204926) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 8560262142076933308496) (lf 155659)) (node (lf 7046766629) (lf 1080958476085739564) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 138003608223764) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 936849882931986452) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 963864887183458348) (lf 1646745) (lf 1646745)) (node (lf 7583703085) (lf 1035926877187604532) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 16845832248) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 10066821142) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 981886982408585274) (lf 14161240211) (lf 14161240211)) (node (lf 136901614280873) (lf 1144016568389845050) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338127) (lf 6493974566855176880140) (lf 6510338127) (lf 6510338127)) (node (lf 1720444884563640382) (lf 7674737335355692335136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858209) (lf 136347495694341) (lf 6375858209) (lf 6375858209)) (node (lf 56630687948871) (lf 9372026971011221946454) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 6493992582353198022670) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 999895880608219184) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 368683) (lf 1144008871808598060) (lf 368683) (lf 368683)) (node (lf 16107839632) (lf 1022421579353014298) (lf 16107839632) (lf 16107839632)) (node (lf 909391) (lf 13288128532) (lf 909391) (lf 909391))) (node (node (lf 7453250302387237781643) (lf 98965106638900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 981886979388424246) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 16845930564) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523817079) (lf 127553416003606) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 117656804573262) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 1144016568389992506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17047478490) (lf 828739301277106188) (lf 17047478490) (lf 17047478490)) (node (lf 3416479) (lf 96768029491236) (lf 3416479) (lf 3416479))) (node (node (lf 6509830169) (lf 1080990361923141637) (lf 6509830169) (lf 6509830169)) (node (lf 7047028807) (lf 1080989262411497568) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 8117396132835138928654) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195197) (lf 104465953177656) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 1026919677798301748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 16845635616) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 7010483406417541988374) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1080962875541815348) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 1026938369496236086) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905947) (lf 1022439175700070488) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144050661371723990) (lf 104463939911706) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14563877015) (lf 117656670437462) (lf 14563877015) (lf 14563877015)) (node (lf 516151) (lf 119853210615886) (lf 516151) (lf 516151)) (node (lf 12986944728738332016672) (lf 747675606019375118) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195157) (lf 120957285662756) (lf 3195157) (lf 3195157))) (node (node (lf 88253503491431971867082756) (lf 6862999537914772619308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 9372026979807314968678) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 118756785979406) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359055) (lf 999907975236206652) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 1062946280693907596) (lf 1080962874132250676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 1130525563401519142) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 7969741119849947774998) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 125353251864630) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1080989262411497526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 639588116927201292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 8191147090228696973344) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14832328845) (lf 1080983766262743130) (lf 14832328845) (lf 14832328845)) (node (lf 1597507) (lf 1144046255204073550) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 5903651735997144842254) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 7231979452087373643814) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1116987273641377836) (lf 1368103) (lf 1368103)) (node (lf 6241787917) (lf 1022401787338113038) (lf 6241787917) (lf 6241787917)) (node (lf 811051) (lf 972865486348091412) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 108864805060676) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 120960238452816) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 8412679162496524402732) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434569) (lf 1022401787874983958) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 104457765879828) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 94567060471852) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 8486529193584326639668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976533143) (lf 124809065988156) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 8117450180428713984022) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 8855401027962940342330) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6376087639) (lf 6125057699778824273932) (lf 6376087639) (lf 6376087639)) (node (lf 140204310388927) (lf 114359947362336) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228079631) (lf 139646433230853) (lf 4228079631) (lf 4228079631)) (node (lf 118210990497987) (lf 1117012562409160794) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076843046387410583718) (lf 7305658328797149446158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473719) (lf 107763951239216) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106501) (lf 3375473) (lf 106501) (lf 106501)) (node (lf 352267) (lf 9371972904725949218860) (lf 352267) (lf 352267)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 139654084813030) (lf 14898937876) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 9731940491) (lf 981883680853491717) (lf 9731940491) (lf 9731940491)) (node (lf 12148170899) (lf 1080966172666970166) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495359512) (lf 1044959921408114758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800679) (lf 8117288053041151606810) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 8926265422) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 8855473085556978401338) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 999876089398919180) (lf 53332690051153) (lf 53332690051153)) (node (lf 3383707) (lf 101166076067876) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 1117019160485757030) (lf 1319057) (lf 1319057)) (node (lf 5973352521) (lf 1117019159478976608) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 936826793187835918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 114361557975096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (node (lf 11068316686594672508940) (lf 1144013269854765108) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832836805) (lf 1022425978070679588) (lf 14832836805) (lf 14832836805)) (node (lf 1085498367919390896) (lf 8117288050842128351254) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957263) (lf 1116991672695062580) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 119853210615862) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765561280206010400794) (lf 16846094424) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 66527500640313) (lf 8191345245313766752282) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972878685320454294) (lf 1080981567239487574) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325179) (lf 1144034160575987790) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 9529622542) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 8191147093527231856678) (lf 3326229) (lf 3326229))) (node (node (lf 99517413499043) (lf 810742497369554988) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 124803965157388) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803273) (lf 127552879132686) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490127) (lf 999917870841004092) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 4228259883) (lf 963869282746941492) (lf 4228259883) (lf 4228259883)) (node (lf 103367511432038939215151126) (lf 124806381404208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 7969786155846221561878) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 131948911968261) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136297) (lf 1117019159478976566) (lf 66524279136297) (lf 66524279136297)) (node (lf 761947) (lf 792710503452540940) (lf 761947) (lf 761947)) (node (lf 1121531562716496056) (lf 7969822190140798730272) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120957017735308) (lf 1144034160575987717) (lf 120957017735308) (lf 120957017735308)) (node (lf 13624729795) (lf 8855419057754612645974) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 8117261024846317568014) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 108862791794726) (lf 3522861) (lf 3522861))) (node (node (lf 92370185240710) (lf 8043618180232095678508) (lf 92370185240710) (lf 92370185240710)) (node (lf 1495245659191197708) (lf 9530269710) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1941731) (lf 936838887815544852) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3506535) (lf 120960775323736) (lf 1138823)) (node (lf 11879653541) (lf 8486484153190006341676) (lf 11879653541) (lf 11879653541)) (node (lf 7583965257) (lf 1022431474689376278) (lf 7583965257) (lf 7583965257)) (node (lf 8523751535) (lf 122052099407892) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 8855473082258443518004) (lf 16174686381) (lf 16174686381)) (node (lf 8191327264458147414166) (lf 811068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 8191291199919214952470) (lf 7852564533) (lf 7852564533))) (node (node (lf 3691192343) (lf 1080966174076698682) (lf 3691192343) (lf 3691192343)) (node (lf 11584834534455804051498) (lf 8486484160886587736122) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 69825364418639) (lf 747674507984289804) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443678910) (lf 120957017227296) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375530511) (lf 1035953267547095140) (lf 6375530511) (lf 6375530511)) (node (lf 1035937878814244998) (lf 9371972930014716657754) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755045) (lf 91268994875406) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 118759067680816) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 9150666019036560490540) (lf 12550758563) (lf 12550758563)) (node (lf 1761491) (lf 1022408385615937568) (lf 1761491) (lf 1761491)) (node (lf 1657386792662138928) (lf 7010456384819777716246) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1171471) (lf 98962489376775) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 119852807864374) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 1022438075651555408) (lf 14564384921) (lf 14564384921)) (node (lf 7986798647) (lf 91269800181786) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 126450682937349) (lf 2214797333) (lf 2214797333)) (node (lf 1423171021246464044) (lf 9372026955618059157562) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332689952801) (lf 107761535320076) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260681) (lf 990882084149493796) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 1117024657909678192) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1144050653250650208) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 7674701296663068655630) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342661) (lf 127555697705016) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139269) (lf 3375485) (lf 139269) (lf 139269)) (node (lf 95119232770189) (lf 837768493180338228) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960776290500) (lf 16845668388) (lf 120960776290500) (lf 120960776290500)) (node (lf 958563) (lf 738672806287671318) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 102263641554998) (lf 3288604689) (lf 3288604689)) (node (lf 134152768102578) (lf 1117012562409111606) (lf 134152768102578) (lf 134152768102578)) (node (lf 122610379350171) (lf 16846143582) (lf 122610379350171) (lf 122610379350171)) (node (lf 113643491687329514818043960) (lf 90170691190816) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111123) (lf 119853210615813) (lf 14698111123) (lf 14698111123)) (node (lf 12819243169) (lf 136347495694414) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 6493929531958414721038) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8191183122324250886182) (lf 3490079) (lf 3490079))) (node (node (lf 125905692598437) (lf 9371756731943835041836) (lf 125905692598437) (lf 125905692598437)) (node (lf 119860392116362) (lf 1022425976460066828) (lf 119860392116362) (lf 119860392116362)) (node (lf 8855486620552901755048) (lf 972859988789870612) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359063) (lf 14898937916) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187973) (lf 126452897726469) (lf 1187973) (lf 1187973)) (node (lf 4228177935) (lf 9371909858729212428340) (lf 4228177935) (lf 4228177935)) (node (lf 119311441748167) (lf 15235153968) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 7674674279463350894614) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 136347495350277) (lf 1812111379) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 1144050653250650166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 6051207673089068548108) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056379) (lf 990879885126238240) (lf 2056379) (lf 2056379))) (node (node (lf 2214813711) (lf 125353251864672) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 1035945568885276758) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 120957419880486) (lf 3506479) (lf 3506479))) (node (node (lf 126455045701766) (lf 8855274919476792344620) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535523106831) (lf 124805575901204) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 828753594659684372) (lf 1958115) (lf 1958115)) (node (lf 3375457) (lf 8191291226307494019142) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p35609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451e3b3879d909e1e728a2c0c51ba920ae41588630fa11e863fe87a0a28710dc23b51418c3e449a196c683065944fe30f870ca27b20bc2f9513b8c661c7289cc6cb0e39442637f868f05720aec88484eea26f1bfc274868f06691cbe3978860a26b104c32047378e6e217c38151278fe6449c82251338cf61a3c23051278fe21c3439b865d2095440643787f0a08b135426985e922012346316908c866318ac3894095952613e4866809522723faa04ad135012a2a4c89c90cd06623faa396c6330e450cc686688d511a20d5c5548a55100e3c84436835f06ba1cdc7d18fbd0ffe44da04aca93219a0c6446b88d1035a06c489c833106ae2aa48228edb1fbe27740bf833f1baa1ecc893872d012a02e43a480b51a910cc637f8ecd066205fc12091271b85411652a86bb02ea13ec8228a88900f1aec38847f390da21c439b872f10be1fcc89947338e66201a89cc34f14a944de108854d0a96038c1db8149218301cc8608306a26b0d040ac90cd06ae2aa4316871310da21c439b872f10be1fcc0b28a892267134c898c6610e0144be0838132a25b1bfc198511fa23e1c32895c443088a00ca866d0cd14fa148453850cd89fa1bfc8968a89088e4334301816509dd43368668aa90d9613f437f912aa25b146c538512b86ae1c92252c1651511127e2528681093d44a631686bb06a21c3a893c0c7010e022407480e7062e0db2892c7010f02448e35b86250e1d44862aa8586a23f1e04383511d843a085c2bb41f98ab215740fc48298e6e20a42f9511b8be60a0441588630ef1446638491178be6217c4378828a077155c33d903b212a08742bb47f98e661fe288ac6ff0665444e27b90338a324444380885f0e6e1fc44369032a22314641eb862b0cba1984386910f885e1342886c8630fe5442e1ee910987b600ca883c41307ed10be21787f2a20b16742c25103a1ce21ca880c6670e1943fe2ad855d006543f635c851f0e191f2e41f87caa1f718fc87cc86110c620e287bd039106d43d61ea88710e5e1fcc436873710be13dc380866109a143ce30f870ea1e307140ff50ef8aae185c85550ed86a629523d2c34714a91e06864886c8e6315542f9882b0e5e1de440c8871050e161c2028714880715543d287a90e5e1cc43bc8819105e0a1c2c384030be51cd639a8780a1d71614874c77b21cf215c40d50e5846a0a02871c22f051e0a02870c6050bea09aa86fc6050c020cb281fd03f0be543761c78586a1b71aec52a50d98e2a431414050d7907e20ba86ac2af063d434e11a82af064d43460a7812aa19f13441fb87f110de1f1a866c52514e1432e3f890c990de217a863c83f0ef943163be883f10e904b606680cb004e021c09650c380a607da182c30500e643063cf90bf906a1cfa85ec373073d162e029858b03f142ee02180a301790b960208217037a07a216dc2db0cf60b9285cc053043207da85bc74f10ba1d9285ac44709d1018e0348063013202d278cc2b306593c56341868f093911f623e84850d213c4e78a8f1907723c4a78ac3bb076e3c52859c1bd03cd42c602a90aca15f42ac30886fd02d13c3610c821704d53c2e7858f0d07623c52856c37707393c2e1dc83b51e1542ae37f823b0c2142a60aa83cf214d428e02990a2a14f014c10d809280030044000820d039d429627286108f0721743c150a383f600c41d050a1877e10c284fc0550786024a84ecf230c763c5a84dc35b1de142662ac86fb0d921a4284bc35d06c23e4a3b5c85d0ed5425610b8053037a07ea849c053043207f23e0c85b0f811d7619381ab0f4a218c3ae50918f461eac39b873310be1fe426986610e11423e18983150125423635d83530e29422e1e68092a1131c2442f87370f46211418f85ef0ce1421e42488570f4d42163e685f30e6620c2841c86f0f45420615786bb064e41fe833870ea0bb41742a4442f8e5e21c2214c429011610ba83ec41107a60fda815d02b09dd41ee208854ca0931bfc82450598aa61a7c82c507985660b8a83bc5570ae940ce31583d70e1a199c2684a39979e40cc51c8bcca0eb0f1c377506182b60c9a82ed0390ffd415e15982dea06f049c0d24a398a2240dc59b90570e6e217c83886930d3a1a6c54f8bc11472416e27c870694730cec51c81e3061a0b9282bc34d20ad40de288905d206e217c39b905790da418281bd075206e416c0ac90770cba1984388887102ca1cbc5d087f309a540de37f83330c1e40dc27884f520ae2e8283bd05b0e0141d61598a9f20e71a74838c4f90e0141ae34e833d0e05416e27a905aa0c7418c39b885f20d61e94397906f90e241b6388865d0e0541ae19090698cc61c0a833c87120cb218c3d250638f4621b419086690e2141868188712a0bf0ab418f505d86a62bd282dc165174141660e68566a0af1104276505588221522819c4f9179e1abc288905110be1cdc4369032a0a71bfc19650518d2a1c02827c3c90bc541363f887372097217c380504984760cc2823c15b046a134c3378326a08b1c44438872f0fe60f54821866b09a1410e316822f0e1e41062f98871207f218c415503d8d2a1c0a81dc2b903f50c8e0ad8322a07321bc43650378e021a4c34e8695153e2f3481ac30d05bd40ce38690318c562da2817c4ed0d1e0cca816c4ed2057113422780328bbb141c1e9838f080d176e2ed80910bb9) (ReplayFast.packedGroup 6 0x26ec19e91e1839a07d479251cf8ab2473a8efc29f047609b28eec6c31c4d476e360812710ae1e5417751d99e62397c1748f248f1b1e348ebc83f0ee947567a18e21059a3eb28e9c2f305b5474602086a520f1417e11a905ea39f170c36291aca39b0a2414051cb839a3d0a8e4c5c3238f18c43295163886e145426950c98e0643248b147d5907e1f528e2c5150e191cde39b87a288ff11fc34851af808246ba8e1c2bd0d21459611a9164a3830a7c13951bf888211928dec041236d46ee0209078a37307d479551b7861a0b6a8dac58523020c7a8d9c6050cad43ae86387a8a10f421c33842858c521afc0fa90eb050946c62b08ce09c57080c6384e278c661c7a701c0431c06389c2c08e2aa35b18c42c951a9888213ec23249698aae25a240dc81b10ae1f4a4b4c6a10b9a15d23c1c78312d246b48d451af861a0b828d6c07f085546ae25e849c902320fc40851a98f0600fc0218beb999632bc1f68beaa337213c39e8072a2fb01cc8be81ce91eb203c42b886491cf0534049478391ea1e0c47386010cae25a437e86fb0cfa19d41529173211e466c379475990b61d6262fc15118bd239e027805511ce1bb48d491ad2355211e43188470ce146b66658cbb07fe2fea8d5c68700a2015433e84a3125e335c2388cbaa353014461348e780a21bf437d88e7184e46a41748c8ea353014c63a48e791ce238c48388ed234f13d48195199984e0ba463a478391ea25a43c19198a34b247419c88cca33319f433a91990de6193c8d2908ea2f345e403951a59902013c0298bfb04f631d28cfc7e9123321743a7478392d2246447a91990c9e170c2cd86d100ee033c07880f501d6467a1fac3d307e91d163a28783052d468e19c89f8a343277c19c8a02a33f1a6c2a98c8119ae313c5f58bfb028e00dc04b8047233e1c04433883f102215942b1820b049e0ecc03980b522fe1cea8cfccd7028e1a1c33a84f10a86117485e8cbb075a12e43f5c7eb109e46763b381b2a33312f437e86fb2331466e26191998a52464e66f86fb2326465e8cb84ff0a02140c5a65197a32e2d842898b84a32f145428c8b44a3271bf437d9193173246565a7851f16e5464e37e86fb231e46465bd850716ad463e284850d1685463642b8794a3171a7c424c857109219c28c3c84f0fd5460e35b86250946128427e838d0e2a440c2c15181a2de1ea28bfc85d0e893ce60a98c5f81e6024a47ac91912d21804329865111ea01040218ce318be15846574a6186760ce444048f581ee19d433e86f1044a460437d86850c021bfc04990a7004601542c9830d053e0d6c530917f123a26f446688f51142073419c83471e7145fe6718c750b0232ea48cc9690d0a19f43008675230624642e686530ca215d43788577044a03dc021809300462986112830d053e079248cc9690c0245fc48c82250bb2194a4b4c67d0c0219d42eb865107961bba48cd17f12d21bfc65182a5123125a68bf91830c1a180437f865719462464078826f061a461c4b48a60a30f0ce48c34919861a246484789170672230a48cc9190672231a8c4c0f5012545fe8c1867d0cea1bc42ec85d7191e328c8bf918b059630528bfc6010dfe246448b917f2312024a8c5c6890c1a19d416f9186a313195c07a836ca30f231c461833b012645cc4ec9185817609ba8c1c6890cfa1bfc33a91810b9a328c18a86f3191e054c16f8c15059629841b6833b053e27628c0c67d0cea1bbc0aa86f092d30cf44fd496792d2259c049497f92fe2604049517f9232245c8b9517d8ed61cea8bdd0650f2545e639f8115106a1d4a85fc073217e1fb23b6c84f0ed926b64d589ad012545de0758092a2eb05540495173854a0a8c04944678416073a22fc45f0cf2119a8b6c37906e611728b5c2af02b6418426987ad8f5a1ee43fd51698df61b2431a871ea2970d1c40347a58d82452a04ac7a514ce025455485fd0bf217d41ab832d865a1c7a8aec8570fc51f5e40487d6a20b055411290db81ee024a3f8c7b90f591e963d284fd22d2277430a916b22ba219c42f8861107e21bc43187d50fe2200486d8a8907aa056c26a50db89fa2a94549842914e210442a683d30c42405c20584df02fe3b4a3d2d16913ba4414554916d22ba217c437886d0f4a19a486d47a58c2a2a9430f87a50e1d45b627b916d08822a2286dd10515520d3486d916913ba185455291051552187c387916913ba185c54d869b0aa621b4439886f10ae217c424915d0ce210d48b65105a2d2277430b8a9b0aa6185455285f90bea1c8c38e913906821ab43648a7d1542295430e82af024e07d4178910522e31e5c8b7c83f103945b62fd85f909e213dc2738a88a2d345a4437885f22ba45ae27c8a92a1af17cc86b87a8a2d30cec3d19168a1ab0d1c86a5169846229548b3c2af22cb0d1418f516390da1e8c38791618cd20c7a8afd08310bd457638087070d360cec54d861713b9456e21b84ff09a145660ad91578a0a13528aac8631001454e0b29048a2a3217c3e7c86f0f9d43762aa90dca29f1adc312870ca29b181c34584eca297049c17850cd871e160a822c7f32089129607480c8812b025425284f7012a05641aa862d219a1fcc389510b8792024a04ad10b0e1614bc04a510b91ae234c817c4fb06671bfc8168333205e0ae415d910aa29342fc039502d8dfe183c11f82412059)) (q (ReplayFast.packedGroup 6 0x47d47d285a30b4a07f47ad8f9b0b023e641d0802b005e031c0998da901ae47ca8fad1fb05260a4413d91f50c76168c1828fb6a3eb406c7df8dd7060a031c1d5802b0742402a8f7c08723de44bc0a58133004e031c8fa91f79de23b0c0bf8da8a3eb47ec84e91f50c7609ec6e644178e9e07f40988093019e47bc57b88ff1206105c7d285a30b4a47ce7c691f31cf9105e09891ef120623fc57b80cf0522105c31d85a31f6e3a848f9c13b0609105e098890311fe033c80d8fbf1d5e04ec1828417159147be8f7920123e547be8fd92011f7e0ba4757474f83fa1d3c04391ef23d6054c0a78ef11cfa06140be8da923f23b0a8f7c08723fe47ec90691ef225e052c8fb8132a41b18ec6658cc904f63734905c0c72413029c0548610a3df021c75791ef02a63c8c13d817d1bae47e476e411380e6044c48c873aa3df021c147827b1bae47bc06389e5014e0274137474f83fa47fc0988093019e48247ad8fa51f1a39f402585b50b66168409d88f115a201cc092873b10ba1d3c08a8e0ca41347ec903863b04f648146e6520784f6375c902c0e706d947fe8ff92010262053c8f5863b1f6e1b5c8085201a402480e7ad8f8d05d239f2900d1fb0c763edc1748ea0a3ff3e0c7df82e91d5e44bc098814b0266021c8fbd1f71e4547f675f8eeb02fe367a8fdcf830c763dea8fcc0a5018d47de01380c723eb375c0bf8edca3e73d647c582e91cf547c60fa81271ce147be757902308e20e8c80551ed824e07d473251eb9f4a3e7c36b8f8ca3d31a4408891dea3cb1824120823f0d22478e224844b006547867818fd50a8e3f628efc6090c0e02bc87f51d182f605d404f80bca37303ac83a51b586ee0e7a8aac6770cfe1bba83ac0a901913dbe3168525018a4234793d0c5050d397e3508e5d8b9a1bba701c1cd04a926ae4d58055093d37fe31486b70e29376e1e984110815363635184c70de5348e6e2827b1ee9345e35090750ae933a636386a3097a1bca4d5c6c7093e12841bc839e8df310fc23146f78dee19cc37c498587820f1c1be493b829e053437948e18d46110434848cb80f6008c0f4487d9d6e395c0c88d868f1f1a8c26286ee806b01048db80348f1322141a188888efb155431486bf19d101d644f88851112155431486bf03ea08d48da40358f061df4021896910fa00d48ee8075118622c446c869b046a1e2203ac783006a47743be887d008625a434e80750f1e245c4d58861845e1e261a587888f1f1e0c3be887d006a01d43c191dd0f1e0d241aa89288f1f01043b9c1cd1e8907de8aa886080eb1df43c78349130900d63c1877d10fa01d400e8083068200d40fb91cf0ee622c44658235055e0c7c0fa86bf0c52100c459477380ea020c00e87830efa21f401a81f7239e0d04021896911c21dcc48b899f045e417c0fa86bf0c52100c49d47738f061df443e803511c207342a9801d0d3a01d404181f7068208bc68b905f0f4621bc405877310be159c12c83f10e11345e0e691cf008246e448d4ce983ea16124c2c03f00824704444487d807e01048e08a6111620cf444440358efa261401a88ac8f1318b486440358682010c4b480350da21a7446e88ef10fa08d4156905f0aa607343d1886f10161dcc3c485650ace095416882d504260ed414681410609261601f804111c2470444048e186821e3e3be803f0082470434e88890e6e417a3bed1d100ea020c00e81f7239e010401f91df008625a43be91dd11c21e3c4c2833d11b2232c1a881f51e4e094c6904985808222a4440889f06a207d479382cf1c011e3e03a8083003a07dc01f8041008633a468b86bb0f1e230c465862d045e0d442a981f51ede3c9c6908561049e16143cad0e905011e3e03a8083003a07dc3c78985133d1e3e0e682ab0d3a1aec03a8083003a07dc02087950f1e0b441738f2a8f1f154c021878f0f7221ac42687090ce213c421a86a308c9345e02088d9135647844dd4ce99152227c4c2c35112ab07d47b248e1808200fc8ef88ef115a22140e6822f067a238412a8075010600740fb80410f2a09e479548e18eee1ee4435906a8f2b01047a2477d80ea020c00e808103ee473c020803f23be010c4b4807f003600641a08357018e04ac8f188e10d761df43ca833d119618b411781f512aa39746c68d17033e094486c4955845e18b4126825321b234040cf8ce88f2b006403f8075018e0104440889f03ea3cac16482cf1bfe353c6ed835d030a379a3bec04312d2020c00e8075008200fc8ef81f7239e0d5c8f1834112aa230c44c899f045e0aac0fa906b0c5a1aec433886510be20fc42b886f0efa1e54436828723ca0bc24aac04312d2020c00e80750102010401f91df03ee473c1ab91e30d76006c09583410d36380c4aa88cb0c5a07d47928985107e219c3814985845e154c01f80430efa20741408585049e158469149558d760d0402082ab039a3c940fa862d130a1b1c72f8954930b1a6c35191e910de21b438a85111309397e0938e5ea3d3154c40587890aca0b442cd82f30de1380e34d86bb0682473c0208881113e18b40fa8f250e060aac2a9886710ca20fc42b881d0f2a161c2c282ed071a166c2b082cd1c05479e34d870291c3010401f91df00ea006403f80c711de22b4442833d039a23840628d90a3cb067c38a51e380ea020c00e81f7008223644d589051152) (q (ReplayFast.packedGroup 6 0x3a40654bcd845e20ca04dc8fd01352e367be8581200526161b983a08f13167c36c40758f1201d2398c62f0e61100e317840291c30d248234135846204d2437c04f2415218e1a2916a90bb1bf4815485b869e3dba42bc5571a2d0a162aa828490ab1af4866432d8df60cb2427c3472101177631385dc909b1bf4470484b8c2a4702422c22518bd119e01d8466907f014c81d483d8c46438a096c051025920d61a190d2905b0f2c215482586ba426a2b1c5530ac5160e2aa858283a300ec0e841d38076074a0e7c03b039d0e0601e8380816b00dc05a4129809204a208bc039022d046e01c811a83ab00ec0ea41198072046208ac03902290e4e0268392872b01341ca4391809a0e422c2c5550b091f2643187c8901b218c406482390de20b240bc86f102d1f7e43787de8f2321bc3c84017906a005a3dec8350f791dbe41a876e8e9320d43a44809906a20923eec8350fb91f0e41a87c28e53213c39447b9909e208a3a8c84f0ea11e663dc87988eef1ee43bb47618f721d823f3c8090fcd1f3640487cc8ebf20243af4833907e44f2413c83f1079203e42b88548f17215c3c547bf90ae203a3dbc7b70f7d1fbe3db87ee8f8b1edc3e247fd8ffa209a3dac7fd0f691e1e3fe87868ee31ff43b847bb90ba1eea3d7c85d0f5d09d642d82748ce321343384831909619c2416c8450ce117ce41985f28e8720c42f94741905a17ca039c74300e51cee3a080728e571cec03940178e56005a394c729002d15962a985648acf154c2b3496980aa46d2481c04f20e923fe2ad898491f7014486848f78df64772465c6fb1c4d21b635291ae894b013c252482f8ab246b2396c6fb0e5920ae37d913a903b1bec89c47e380a643c22c5c2190b151e8e10b90c28f0b155c88e477580aa42f23a7c051225d1cfe31590fc8e7b1bf485a47398dfe3c62393c217216507ee02981fa83ff014c0ff43a180aa0e821d2c05507490e7e02a839e873b01541ce43a380aa0e8a390c6fb0e411c7e37d871e8e471bec391471d8df61c72392c6fb0e4907f602981fc83cf01040f344eb8dfa13aa274c6fd09d10cd637f833489df1bf427744e78dfa139a276c6fd09d907262ae81c886fb156c1be40cd809e03322ccc5590b3104be028812e82670144099413180a204c2065c04f0195032602780c8817b00fc05e412b80a204aa2bbc5570aed15ee2ab857a8b2f15642cb45958ab216522c9c5590b2516462ac859083cb01040f241ed808207b20f4c04103d107ae02081ea8717010c1c5432f8dfe0cba2bcc5570af115f62ab857c8b0f013c8dc45758082232a182c61312d107e637e914c818f014c0fc409b82622bd4569809b018e0c142cd81f315f60e8c563854f071e02247cc81fd0e7a3dda182cad315ea0c141d18ac70a9e03141c780891f3237242ef80e50c2e15b46a089ed049e3d221f0c357156d04d619d8134845720ac2f9413582b6424419140c795ea2b4c35e855511f204c457e8355026a21b4437885f0aea166c2c381ef018e2bec34a859f0e022bbc30b822b13da024c821873d07c23e6a063caf50b02031a2c3c875107e207435e86290aaa161c2d3c38f158d15d62d38af4882f09441268d1c8137026c20b8636845708ac0f081df0ae9105e5698af507462b1c2a78521071e02247cc900903fa1c6c7bb82791fc5026e57a809b082e2b4c2d3cafd06aa155435e912310ea20fc40e8629219a2b1a2bac9ed20d6294a20bc6fb15a62bd41d18ac7018a0e3c6e48cb924120332182cad315ea0e8c563838f201504d61aa85231bfd04862558dce8137026c09a81211eb607f4044841682431b4456988fb11ee04c4109854f0112033c0fe8f7b1ec639c41dc81210609153e5698af507462b1c06580c5071e372220bcad315ea0e8c56380cb018a0e3c6d142758e4e005a09ac09b11f22bec09a84c915ea167c5778557082e1b5c13a8f7c882f155c7b182758d4e447204dcaf50b02026c063c0c707463e62063c59b0dee12a43688af50b02082456986bd04f609e40f98afd0a4637fc436887310ee21bc42b88090ffe1f8c3af847908ea10d421b8add15ce031c1b686fd035a039c0d3854b1b92056427890ad09d9031e5738ad3024223ec47b80c706da06b42a783b901c60c120f9c6c3024b1a8c378409b95ea07cc2c0820903de166c314855515a623e447d88f702622bec09a85750b3e169c044822b04f609d413c8aef039607840ef8a5313da0cf41468417018e41ac09d812510ce217c039883f10de1ce43ba882f0f4621b442d82590be6417c891872701362adc57e801706ae0dbc1d08fe2882f35b46128c272415031e6d98fb3018e00ac1d041358bc604d40fe81310126105c3a7873f1f491d3e5e68afb23da2e3239fc13103fa178c901857595ea167c57785571eb616042ba8f98882f04c40fe8417179a2bec8f88b8c882f105c09881fd11fe1d3c39ecaf50b4e2b4c10980cf0b0209ec13c890323e61cf40a281211cb51cf647d88f700e61cf439f884f106a1e143cf91eea3e7039c1d18dc8a3df0a5c17f836b20d60cf442f886f0f4621b482f9123156e0d5c57e490387463eca47fc417026207f43a781f504f62e2c09392051ad91d3e7b186d709923df22bac6a707420dcc2ba45a3a1d60a1a20bc1fd0bc6481c7c1413583fa1d3c20b8087026a47bc57b88ff1206) (ReplayFast.packedGroup 6 0x2ed43d4866b250b0f543148832882b1054595928516791f8e1b98462882b0d3c8b4852b0d961c7c302912d20a647b43f1841516d22bd60fa8f748f5b45a437d86c30d461c7c2ff852b19d210fc25e86ef15ea0f0c3ba846288f3026c3d68b95251211e45d352898d2a41c443387d522872d4c5d0c0c50c5e376a23cc357164208d4157897112de1c6c38c83410d464a245bb812708f21e9c8b3833b06722884543830d240e363437882db2056450a23cc6c1231a457417882ef03de07d41798ba10de61664254838d08f14a261ab8b21172a33a425e8429061a0d748f08339150d450e1b68223036e024a3d6c35709e2026c8a18b2b02b60f5441a87ad09a9450e04d9143250f056c41a87ab0ff20f548ac514386ae4a148a18b3ca50b1a5483888670faa2c2c208927aa2870d5c1ea87190682026c351928502b24a1c58b81270d82345c3fa918d22ba450c25486f305e60c3417782ab14c94a1e1ab8921123e33a425e920b08520c341ae91e1211e299419e89ff017605ca942c6a306ae1c6426a87f50ff2457443487010cba1a74532830d19d21bcc58b84a92507049c8a152818d4a40d293fc60f04dd49f609386c1228549ee1eb80c50c5e102a93cc2af064149de0a78130a4eb086c0fe527387ae2db2938c6ab08c149be230845f24db1a9c1c5526b887e1182934d0cb09a9499e35582dea4cb08fc8295263810e10ca930c14b02554956288862b0662104492a8ddaa4bf2464395525d83c6496e30b857ca4b311940a983c70991495e11d9052a4ab062c2a6525385661a42928c6af0d2a17a2908d21110e1493e34d8700a49b029c066524b84761ce2924c23f248f090489550fd83ae09aa801c15101251e1636287848137026c57390fd2005491636486350e3917a682684d10bd21c043c0870ca4870c343785241a422200291fc8110ac548f62cd86eea477166c1c685908f0b16fc3c25239847648be0b29114882b03146e240c381860f4c20a840a8f0b16442cb85f50f0a48bc86152378882117291ac7810e0548ce0e081e4a4630594199522f837a15da916c373073948ae34a922989f241c42089227a17a21a204dc09b15ce2b1c214922589f2104427d9016a4471c0c8af8320a4431a6c3fb88110aca072c16d521f8c6a1b241e083cf0b21487631a86c90b32164410e85e4a43710fc22e521982fa3a5290bc16f01f1485609584a2a16736cc6eb86d71b9d026e5638ae70a5e14ac04d84fd216548463978700a1672b1c062862f15f61a548595047a4221f421f0c21d2185026e5738add07ae411c04d86a307c14836434870087c313d48b486c90dde16fc577869b0e02217c880915907c1411e04d86350d921bec2ac84830b22166437385cb08fa40ee0e290c295eb1a4425181092401026e57390fd2006483457d8ae7208e2b4c255809b011e04c457a8ac70a560e3c27c903aa373205c428503b95ea189c57d869509fa46e4752901f09be3b540c8903aa3730f041e591b8a08f483457d869515ea2b9c27e8ac7208e2bf48a7921390e248463979070a08f411c573520f9e363c442388e5aa41b2bd4573920d15a6026c048808f011623e45638531071e1b0c3c783cd213e46e2906d20b0135215e2e98856a4171b1c26086a3087e1e3c1e48462a4130b0c2b248318ff220c2903c6a3098a1bca902c72f10a5480e0839201829a04aa4d5c6c7135605340958da3005e0e7a04dcae721fa026c801cae7158e10a420890189da308a42ef409b89fa026c57a8ae71da22bf48a788710e5e400c57a914f10e21cbc88e8afaa3f31a5c2cf86daa38308ec88a5003861a41cc5294ed195ce2bd48fc8ad31da22bec2558ac7074647041c780870992400a8ffc2290bc53b468fc8ad301362bd456383a3071e2b1c47e88f9062a423c09880c51d3a372407391ed1e2205f476851f995ce2b1c823c52715ba1b2c27e8af509ea0f5c062904722b2135455b815906ae1c7c302912ca08f189c82351f58d461bba8f9d15d0fe947c684d84d4a3df0ab419051ed814a03328eece9508e23f9a84dd0cb0e11026e84d809b010e47065698ae715ea2b1c1d18431071e46e62089000a36b061c2a5509b95ce026c04680870a9e2bec2f1909aa35f1a9c83b509ba1fa46bc065909aa35f2b1c57a81fd019603146cf8db31bae160436b8dc90906373a2a7c6c7011a130c37b854f0de546b605284a4a2d70294064515b81ea10b28a6c6c30e3944f627983d522b544ee22084e68f0f13cc3c3513990e244be397911d8d2a41c22eec4110bb943f62878ac6a1e31a54871c4f7209a345a869c0eb019543463ea87f6a19b05fc2a650b58906132204dd0b5013542f63998548a16b10c407a80f706d9345e21b84f70f0f0f54268409b81362b1c2878ae68137026c573901908222b1a04dcaf50c52345c57d869515ce026c3c38ac7018a149c859cadd09ea40ee380903b10cd42b66c581871ad9426e6ea80c5158d420611385dea0eb0f5c26850478fee40ee3ea8ddaa0570a7414c80929edf00bc0954f19820e04aa713c3d509a91e1e68b8afb15fa0d5457a86951c4d0a5e39d8787052d389e5738dff89f244926d1c49f093a112c0954d1799d2026a2d3c44709cd153e35085de8137026c57a88fd0b4e0e8c563854f018a03a46e445a78b4e2b4a62fc235064d309e11385e2984b)))) (q (q (ReplayFast.packedGroup 6 0x500e07a842a918b0b342b088c4a7f704bc017937f0b1e0e82249c49309361a424a3c04d1b92125c6ea8bf917f6126c9bf8dcf0096367c2c693fb248a375c4a386d7240236ca4a3c9c90a4a251aa00d37f02654ffe1bc83a4a147023c04690a2a7fb086c0fd53fb8b1a163c37753f9809a37242a3853d1b9a37541df9329092e00bc097808708554fde0de81e4a7eb08641138596a4cb0ae493253f38b320f842c853f18afa088c83b539d8d2e4e729e9c6c327a54fbe07a80f706d134de69b8f41049e3e3a9f6c0e722d54426347910890bb183c11f824110b94fae1ab872ca7d3423c04985d90ded4f9e14f8652a7cb1aec387538fa71e21429f1c22103d94f8636691e4a7bf13c438053dd8ab21b3496ec43f25b94f6e35c84370cb5426e68b84f721354f6691a870c8cb713d42f446598cb617d432c48558aaa21529ebc14b025d136e34784db09c640b419a53d5a196135a9e9c3570e3d481638092050db1433620c83d70c4213d4380886710be21a43ea91010e66102c86684d4a7a3149c39253cf824e39629e6c14d02614f2e40b885ea793219c413863ca78f0d5c95253c589521282884c4ef07ba44229e1c4470939471635c91c4a33b466c8ce53c18c2e09ba9dfc5a90db145468a88700a77b21cc40786d8a64308e411e9320a3731b648dc8582a7771b6c407883aa77316f43188650a76f18cc40e53b5a60e1c3a9d9c22303d94ec61e4838aa75f0dfc1f953ad89ea41d49d5c7f910d21c1a9d4c6630cba1984349918d22ba0bbc23b82f309521bca9d3c231063d43de30f86af0b5243dc38752478d1e4dec9239114a74b0f6c1c5503786a640da9c8d39110e94e8e1e884e6a743078c30b826aa6234c44439539f887e13229cec5a90ac520364068852a47f48fc42c539ba0721c3a9ccc61f0a0643d43865397856e0b7a9cac27304de075c11e8032a727110427d9270a723209c31f538fa0721c329c6c69d06721c0a9c5c42109f2152294ac6172529479637f91e4a1ef43dc31e4a3994722ed29c4c77d03ea20843cc82f0a077172c81d8598a70f176401a80928dc31b9c3708690a70b0b340e75383829a1bac3729381825e4dfe08581090d214df607e8116a547177c95185e4a6f70ae411f9114a6f3045c9bbc2ff26eb1e843aa53738c2e15da9b8c14d04360c5a2c4c589073d4dbe06c8037009203f48bc536d82a2039c88546438c92190c308536b80e201b403487eb8fd612ca9b4c3c9267d4d9e30985e0a6cb1aa42be53638c6a1c929b0c54720414d7e2f1935d811a13229adc0f708654d6604384c8971b2e34811535781e210c29aac3c307454d4e339868108c11ede3db8756a6a3054c264534f8c7640a29a6c6ed0bc54d2e1d7919aa69317ec307826aa68f083401d8049027645229a2c229079e1bb42f25343828603f42388128a683114c22c8690a67f15ac1c5531581ca4c5299ec57107154cee0868690a67303f408a53378dc2178436684c8a66b15c42f2477180de01ac03881cf0ee21d543a5932d822e003c05a401380de01ac008801326594cce245812ea6631bb418b532f8e8e02d2996c0b525e60452995c0ff02294ca624b839ca64f10cc2de838aa64b246408a53238ee21d52990c2b700654c7e04e80e501914c76833831ea637087c0f450fba1f61c0298cc6ab05be0b8c11081e6a62f13d428187f2a217010c8855315813a02f2989c44709414c4640786daa61f1aac89584629ddb03540698eeca61b038406b8d7e9beb00e401e803b1be94c2e1db8cc4a61332cc636858119a526161de8984a60f203c43953058376073a981c26103cd105627d841490b707d442d53018cf6445297fc14b02614bf607380ca8eb7045c48c875a882b105429752fb8322360a20ac41509be4bda97cc7cf0f8d4bde1ab92f5865e44b434186050e3d4bce3a48752a5df452497752f18d5e1c42977c7ed096d4bb6083812ea5d70aac17752e9845e450a973c87710d21c4432e8700a5cb049c17752e388222c2a970c4a924794b7e35792b4a5bb1aac34850d98c5a436296dc3cf0bc94b660e6869f0ac94b5e2f88326a5ab0d5438852d386aa4b3a334c6690e294b4619c905ea59f18b438952cd8d622122965c349046a4182964c349046a1fec3f89060a58f056c19252c5839a0b42961c1e305c54b062088a6ea3cb0acc8f28738a57f07d47b152bd87ae18bc20652bb83ea1e9295cc0c507a60a1c95bc7350be541ce8398a86a56b1c043c08710a567010416d52b1a3ca445281ac6a3056640d2957c6cd0d214ab63549076a55741c443387d517422dba954c6a30dfe10fc3638ce9097a128418a812b13560aec2ac86908f0b1a843c252938d3a4a4a4d5cce9097a482c4d552a786ae437e39087230d06437a952c6c30e414a8e3628598a5431b1c352529f8c56423294ec1e305b54a6e36186a58d4a0c3437952998c0a1ce294bc2b32229105620a852ea52b078c2bb5171a2e20bb2949c33d0e114a462aa86bf10914a3e159832e8fe71fcc3884bcd8c5e2f32946c6ab08c547ce8f9913ca517166c2c951f3a3e611da944c2310676459a8a1c0c50c5e0a0a411c7b10ea2045a3d6c1330e9e042419744799046217a20ac4f108f210543d68ba70d2a1c0443387d522862e52943c2af0f49105623c916909e2026c3d6841502b608d4943883510c6) (ReplayFast.packedGroup 6 0x538e1df83a2a9030f24a4054e1862e1b1c09754df8122022c1309303005202f22cbc6cd0b2d4ab60f292ad03cd53763508576a9b7192c13182a6a9b303ac8b554d78ae207a2a6ac0ff02860452a69c149233553460a486d70971533e166811aa99b18e4216521da43a176a009c06f00d6004aa65c04301e2024ca64c0250715531e0a980f52215531607880bca117089c84554c3815a02ac30854c18d4e5252a5fc18d1ac152f607b82270c9e0a9aa5dc2b5006552e601881e6a96f03ac215416782ce00ca8c4c14b231145ee15782f122f60c7aa5ac6cb1195494e37f9252a157470485594b382c2057487f54b181d221baa57c3d307e543e687c8640a95b19e434086f2a9570efc1cf54a9969a146c5bd54a7844209a29acc08b26b10a0e3118282a94b13ac27684470a6140de81b876110f24232a51c8671022159aa4fd49f034d5286223852709cd527e3af8876a93b10640628dcca7b31a549ec484f846a213aa4dc6310b2152663ff90390e7d4ce609b9338a92f125c09754958c2615da99dc24503d516e63fe85b8821f043c99d4d2781a2349a12fc25f0c21524e01e83b1229152461e08092999b333451c548f809a4672a46c10702e5522e31c84288c930f3430b86490bc952263aa94878f420c1a139c3cf290909a613485fd04e54c3e0138021003600b4987533d87924cf2a42c153288d520e01690c2a64b12dc99287e8a90315c42f0533182aa4cc2a3fc58d03f551f61e1839ca8f70eac1c854798452024aa3bc4fb28eb1104276547381ce0322a38c5cd0c26194aa37c3c1073951b63b281b2a8d7088c84f5469888213a2a33c3cb09914d2e026934aa8cb006c0108092a8c7006400f809285b30b6416b8690a65b45fc9965375a6ea046aa30c3cb2805517e1ba838aa8bb211c40c9120802701c4127801303a21db43b787470ea602d40078114a8b70b5c0f4545984521782a2bc4f71725515609f932a814302840518610a8a7121ca255451807206cc3b287671232466c0048114a7ef085c9fb544f811a04c28bcc03922f1513601c8143076e45e2a25c14f25d9512621f84a6a88f00fc0768092a88b03c405180bca88703fc1668116a883021c047842aa87f0234047858d0bc54cd61e49334a87b053c243812e8e771cec3d082fea87703fc8cfc143022a467c2595439820e23eaa1bc3a3074a022ca1ac02b019150ce11482210aed1f0e21f84bd0d46118a002c7c3229200141c8522d877a48b2845c0f7211550c60fd8029019150be01e83b3229150b660085811811308e2388c22986730d42a38c3299071824a164c5598aa314c64182cf18052fd60698bf4a85b09c498d826ea8572ff40a18c46a8530b2c0a08116a84f0f2c9ad54178aae1564655ca971536168454c4ca9995232ac1d88cc49c57505c7158c5aa84b0b3c9825423828e04fc60654218c1215642ae8f0d9e1a07eaa0fc041007e09c2a0ed1490dae506e3cf8306a833026405a531b8aae157498d540fa81e2a8262acc55180a0b245ff4c5585960b3462a5417841e08246284ca987720ed4654517d837645f2a08d4110e55505606c80e117c1504e8cd872b0e8e4cb648c932ca823246408d4c7d998a151c6694c6198c231f41028c7098c3084c1048c60a7f30f049fc4ccf999e32f429e8cc0999f151c29f8cce981730342a38c0aa81f1674552540d9532167c54f540b81a24522a04c5570aba428aa03cccd175a16a45da4ccd8b3e16845d74cbf997e151c2a28ccc997f32fc2a18cbca80b17c426b53fb8aae157411181e88ffb1ff439d53f98ab2156c24183a099ab3354664854718994e0e1e2838aa6e30a6c1148652a6670f149ab529581e210aa8cac5d70ca142fe2928b44a14708840f448d58e16465c8ca48c5811e02342ef4809879a193c9ad47ed82c6057c019458f8c3e1abc387449b8d524a5202dc04900b635b2249d0bf0965016e5fd8bf9009a012c6e48d9f092616342c788c500b61bbc378848b2705016e5fc8bfb0096367c0268dc90926163c462937f00b64ccc6e7405b91aa157c24d804b1b3e4dc46d98bf917f601346e484930b1e23149bf858d1bae15fc02e805b0dae16e440487ed280e4fe409748d58936012c6cf93711b6601346e484930b1a375c1728d95214623546e750a38096367c5fc8bfb009a3724249858f118a4dfc99948c5809a37240258d9f092616346eb858f09362fec5fc867b0d461a9c9b882e51b6636549fd8dcf2682371c4628d56928f185c83b44938096367c0268dc917f62fe44a381fb005a0714a028493214604baa02c04d1b92012c6cf894703f600b49998dcf212a365424d86a30d4e4dc46d993fb1bae0f0c2f053fb8d46235636b88d4a667053c99949478096367c84a8d95009a3724048808d128e373c24583a1005e04ba4a3c04b1b3e086c6d9821d1bae126c25486d70dee235646a82cd1aad126e0268dc917f22fec9fd86ab09364dfc095804b1b3e2fe45fd804d1b921aac9fd8493038a122c046894703f54fee0258d9f009a3724a0293fb029a053c8518db31b9e163436b8dd6a80b0afc004805927f64fe46ab87e91232045a9fdd4050d56012c6cf804d1b922fec5fc93faa7f3016402e814b029e362c6e793f90971501e0268dc900b20174234848b096e373aa02c04d1b920f041de808f0d56118c21f8445025d)) (q (ReplayFast.packedGroup 6 0x4dc2af9c8730e2957c62098b04a4770f4c31e923b080d448642f90390e7e2b023f2d1210fc957be1a98ab0a30320d48c0877cabdb0cf491a485b845e216aae9c6132ba557ae0db95e9879a10aaaf3c61f29f157960fa92b8a787149c9e15405a80a0c9aaf1c2312af157868338326a1d343a414355df843a07f2ab7c1f52add577642488650e01576e1a282af02b6556aaecc6af227d417e1a4905eabaf15642ed8ce0abab0d5438754a1a7a2180ca5055d38b7a194aabbc3d72aed5746517833d1529573e2958720802f005c3b455cd8c0a09baae5c61320ed4f6631593d8aa4f5494a9384e6ab93058c1ee84eeab8f2c14ae2c62b0a4a1c32ae1c61504dd494628e925090c30cec4304f279e4e1c3aae0c5a91759566619c9598a6c714ac9b155bf81fe4de2adec17502f6027c0b455bba98605caadcc3492a0d56de98f8172ab6b5284301881cab673f647f086d71f59507e30783db07ba507c01955b18c0656a2ad7ca91082629b2ad6c527276d56ae3658690ab53111c29384eeab4f183c27655a580820b8a9e8c6cb27a141063129040ab471a0c39252b18d9a4ac288dc5550c5207d488d55a18c5a1c3a85fc523217d567e30f9234a7374e6c42f559d878e1272217c42f20e9566eacd85250a3a2d3aacdcb990a362d82accc70520bd565e6de818d1e055656517851d1435564e1e1849e8893128424f8449073d56460b2928eab1f1b2c2938720903b149c40e558d818a36f2ac5c83727e5562631a8590a10b4214a5755878d961272ac2ca150b2e28a29d7c59b275d4b362aa92ccab07181c3485581a9761a4230cc56d0c314b9636092e4aaff28dc2ce8a3caafb1b142c8557b8cf61a0c37a557987a620caabbc62f106555d602980550b31553630e954caae70594a8f557183ea20f2ab7c61d0b421ac42c253c38d964f0aab6c0ff022d55ae2d086b10db555a6310863eaac31554ab051c3805e00c48e15567888e1a42ab2c08f011a1792ab1c7a709ae17b442455618d7a2122945d0c7104e0a0431f81ef25151d063df8740aa430ad4a90555f8c6a1b242c9555da1d6450aaadc7f50ff621243f885ef064d55660ec826aaa4308e4a905557808200fc134555583de164a1f1c3e30c81554e0178168a587043c0b446a98d524b0aaa8c0ef017936066c08e4d033e3c021bac37507bd395e6c38e57033e3c72a5fd551297e3a32aa8c189030a36ea89ac6212269553e0c68d5eaa9b168431f485d90ba442488a554b8c4618fa77fc6c50b253a2e0bd80ef23a136e66dc8eff030a3a2a9d7d3af20ed55262cd81cb0aed16e61dc85b8906f01541cd8032902f205c41b5547829e04baaa2c5a1178944de89b860f09d5550e78a88fb094d4fc642e9109066947162be93f103c944868b79120a21f471421b8515221d550614f953f8c2a195aa9ec235055e07d4a9dc2ed050254e68638796aa6f3d141298d3ca1fb08e487e55358b3618faa99cdb3279a35b2a98d1ed019a029e0539114aa5f05fc6de552da79a0b7aa95c5eb0e1d54a634d8564889f54943f684e909d6113ca93c3dd0065549622683db09cd49a61ea84f724d2493aa91c03300aa448aa90c1d70391547e15991c0a73b16a44088827273a0fac31e551d87b61fb40ba551b8e06457c8b352b787ae4adc8a155198c2a08ec13555058b524c46988858e8f2b07d43ca9504aa2f08a42f253918c3e163c2d49390aa2b1b0c38f517183ea45c4a89c59f0ef953ce42f85eb29e5544634f85a929f5527e3168525018a527c38a51f187aa13dc8f853bba77618faa87d3070b1d543619e822f051e41ac701950b8eee21aa91ad2350e1d542634e86af0b1e16a443a887310e22044407872f0aca1b6c1648702aa0f4e348af92d0aa0b16743be53a7855a0cdc9d354fb85ea1ad436d52b98c5e4ae2a2ec55528b9514609f9450a70f175c9c352b18dfe4ac28c1c5552305182e30594faa64b050c9924005809a0012a10c5f728414eb628093aca6f305049bc503b8d0640ea993c3c5264d4cde1e39336a19f0f54867507f8d7641fa9ecc6af27b140de2919036a6df04e49b7535f879e4d7a9c4c6bf2711433628790cc8a9f023c2a751238c6a448a9f2c61f27c912060a78480a9c30534a7054db844e536aa68c3bb29a1533e0a094cea9970f14a65518980a24622a53c225294d510e0a09442a84b080ca1253718c2a4dc2a81c13f02294db6114936ca70b08349c2534d84524d3220ac4fd0829540628888d0a3f31ac48fc4ba18a1e2e82a40c2232901535e11194d6a67f0f3499f54ff82a6519aa2dc22128b54cd61119334a66308a4998547f843a51fa982c2032609320e2fb8c828b130f0c2c448558c4e2152a7ec10911f54ee630993b8a6530efc9945303843e4c0a776c0d71dd94c36071930ca53f149494f405b808e016a9b1c6c926c54976354925c92d30efc4b447838bf21e0a3d1c1bd0f451dd61de87748e4f0104393507f868e41fc86a51238d924fca820c5552082448aa7dc10f015a05a2a7cd21127c952ee15b94baa9ef48d49f250c5a18a450a93dc51b24f51c163f8886b0e0953d6361882aa9e7420c18f54f184760cb61ab832ca9df10bc38a5175844a45d2a76c38b005602f2a75c21f03c953a61e6864f29cf089c2f244b5908e1e4c1764481890204ba258c4b100de12d2a72c6a70af5) (q (ReplayFast.packedGroup 6 0x1a6c3e58827275d4a86594918525422cda941c6c30bea1c7c1a09185166e1a8c5948505156a4a0c58a92a1897a4a845848a63220b1a748664e5f8c261734a388e5f10ae194488286f083ef07dc2a6518591ee0d0435183d5165213cc282891b123a2ad49418b15097a4a846748e5d2416298c179831506b62c2459893e90d3a0aac5d0862f0aa6581c3e8903f13fa08b430a9184a5071b0c68b86c1024e1fd48c6915d250612a494d86f314c60bcc97552c3a9864b0ab49d2f32671483658a8b290e324f340988d8d029e2ce4255901ea08b411498b87f90cba4832b48c1271d555a3e0528168ad1b1494198568b87fe3a82b44cb3b22262c22b43cf0302fe5a1698f8dbca8f30f34a3c56839baa061475656818a1259fe35c913eacfb144c871567b8a2a438ab3cc6af0e19397635386c7097a39729d7d3af166159de0e382bcaceb10fc25e84a0ace708640e190c2ace31f54206517d840645f2b37c13102561b1c9bf523fa3f2167c91f4113828603fc089566da27a10dc418566b90ca1c0ab34c6ab05c5581e949833d039a581c43256678a2e438a82bc6ab20ad54a621b851320e923d6a9488f5249d59961bf8464acc7144c84d566189e21192990d25d2cba1aa41c39320acbf03f48bc562387aa20caaebc5572bad4f6e28193daa55f1ae4b1144818dfa4aba085c10b09014db6027936ca69b0f3c9a6545b8382516ab28c3092ca1597630b925d03c609c43548387017252eab2dc3d509e60fda406c59f101a47e2b2cc59f1791595e3ea8ba0a1af08d486b9164acab0f34a5b5653846a557496855898d9256222f7c7f50ff621243f885ef0649594611182daaac7558c7385371853e4dc2b27c59b2bc1498e0479262ac9b18ccaa0564b843e0db2b24c5a10b3e2a622bcc5bd0af142161e99084ac8f1044a5756458a1e48a2b20c3591fd158de2109016ac5b07649a455f990021522af0c621083218f2874c1f521d2544a9e5d24f2796544aa02c345280945961579164abb708d418f480d901a58daad0c8f50e0156161b9838aa5af419488692d6aaf31a9c4a35469883219029efc4210c814e6e30f863ca0f7143483d44cfa9761fb41ee84ec863b1a5418e83470d6a133a988c4fb28d12fce28184f52569133e27c851125690c761a38bf30b1e21c4397938d063a2fcc1a386b50d2a5904af384f109ee286c2209644863b0d1c5f9869529ee133c9ef95e709e2213c18e83470b1e21d430f86390d6a55e49cd849b03c6166c16d82f326214e6e3558b9308824e6aabcca810882578421483d12b5e331c41944cf855e1ad41a384cea7bf1a54af3939d8b1e21d430f939c97e70d1c35a82af0d2a2fcc9ef832717294f7eb168bf306722a44355964114561a541a386b5088213ec9c984650952576c1bf887510e6204440786dd0db20bcc2cd82db0936072c2b38bae97e71a541a386b5055e0c9c5f952d7a5ae13625f9d62d06721a5435a958517e62a043558965053e555c1a3870b06320d64ad0884f27be21c40ac81b7036a1cbc38084f102f202e4064957903ba075c049912b2c7649c2abcc29f05c60b6c15a9371212e430c69153dfab42213c43881590e5e4f7c0ba4bf3ab0a0a7cb16833909f6110434a83470e161ad418c835917e61aac9c9846509520dfc1e3862d0e1e21d44398811101e1b7436c82f30b360b6c1b1849b039607740db81b50ace25fa5f9c3190e160d6422083470c5a08d4ad095e110ea29b41ee80c5019a2fccabc5585ac5a0ce4b2086950d6a1b4450d8897112a275c22084fb0d564e4c23284a9078e57e443a88731022203c36c86dd0b360bcc16d82df03960ad42279647036e06d49a8809308d2120c0f082172b0a167c513564788821aac27d846506fe225444b81750fda0e1c2b38a26ac8b08d442795e102b20f740ba8179036e02f2266c4cd1091590e1c58464a7374e4caf08465078e4e92267c695064f13dc95a87012736133c42f903921060c9ab20c33b2c5958fe1ea84f322b14ebe1ea8421275e18f2a7dc69929f5410e1ea9042a77f1a5c9df563d8a1a0cc2b1dc3c708c914668159184885f589428c842eac73574c84a56378d2e1592b1ac15909f613b2b19c4ab0a9158c625086cd0ee958be3ba8462ac5b1ad434a9610ac57140c3c35629abc61ea2b13c73320ab143482a56258c56146438a56238c56147c38a5611868e1c0cb089234ac4317ec3018652ac3f02240438316ac3b096c1318610aa570d641b44327aa560c9ab0dc35906c9586685c836c8b2318c42ca43998b8a1b3431883990b21585e144836c909f18b442752e9851e4ba29e0c23b2781585606292bcac270bd497555b1ab622072b08c85f0bd6420c86a560f824e3a92957c559255d57e694f8a08abb71ad4afc870eaac705f47755405855e056caed9563280958360848132ac17185432955dd84de550432983cd25291c16382831ea5130cec3829288aba718c4ae9539babba179c9cd8700ac1314945ae54f78c3e53daaaac6350d925552b03c78b05a158164fc906b14bd580e41b8598ac030f1421855e5869e1554af255ff82ca14aaafed0790612079aafdc087054d11e62a98479249d57e630f862b16b9563619e958cabef40e439f8b4eab430d44ad055f5853e5462957c447255d57861a382af09ce13b427e81592bc21c429b8c22121c2) (ReplayFast.packedGroup 6 0x18b400b8a2d045e0ccc0f78f268a330ae411f8334816702cc0b28b96887b36d477e81851d050dd674781851b79092e5db81ff12a902ce1ba8bbf06ae0ccc00b84f702ba0584059877302d605bc05e93151e0a021c6e0818502563a42059c375177e0d5c27b9265132226540ae81610666005c51680b31f860cf454982b30a3102ce00b8a2d01660dd45df835709ee49944c8899502c20f540ac833302da44ac21e833d04961aac549443d9dfa385c09f81b30eca246408d8115252610f49ea424b802e28b4199833d0496094454982b321322ba488d8bb68ee70d5c9328333002e28b44ca89911a6a0cf48958a930d560acc84c81ff15d22edc0fa8d2086eb14741ba45198d5600cc8959319099b0e1c23244b5976249941998017145a2a4c0f5877286eb0ccc87a833116bd0dbe31390dc86670d3c574432d8a2a1ae42f4423786a62ba2119c6330659005e1ba8a9315d20aac34e83331762185c11d89951322005c5df83530d7608cc5db81f521562e5c91c81652462217441f84f109fa579c96a8bbb10e621c414f8b5f231a1cbc13780c505da1c2498f82cb1a9d08ce5748017177e1aec11992391b3a2e5a119c23315d2005c1ba8a9305561a744ca89910d060ae41948237172e13ec918423795d22efc5af929f10ea1f5443980c50a4a1aec1a984cb257a14bc1c696a91776579c66d84cd1db508ce5748017177e0d4c8248165172e14742978fea802f0dd45498ae905561a741998bb10c2e08ec4ca89911326263c1ab92572092499434182bb02c205944658033172e2eec1b78519176e20fc2aa86bf0c3a0d3c0fa8f6521fe05bc0b6826f1a423b8c700828901b20b2c09f953b096a06cc11b8233087a005a87fd04902ca2e5c27b8f708a330d5c932863521de0ddc8914333a1fe2e5c0b290ff172e2ba428c8bbf06a61aec1ba8a930d3e08ec4ca8991222a442419984fd09e24ad287fcae90a322efc855c6bb1b3b147487a92d48a3308ec1ab912d02b205945cb926909af146c5af437585660dd491c8b9686eb0dd45dd924b0682547c0ac86ab07aa14642fb8617176213dc34d924f10be440426b8435086e494c5c186cb15d2579c5df4519932a26446ce951f02c2057415986ab0476415c17181d703ba00cc895846524e20e0c0aa851901253676925951f0476415c0b7835b04dd0dee04f803286eb492c1ba8357177d0dd66ce89950c2a2644ab98b9724960d04a8f815905661bfc0b0815d215643fc28e8b5f172e0f54355862b07be0dd41bd86910d5a1c54438910d2cc213526cec615056618cc3188bb716be48e429795312b36031414f90fd15d207fc0fa8d9caacf1bf4ab356b584620cec18f54f3a46a53cc38142e18d56010417053e18d560accad293e0abfb1aacafe9396a323465c8c84b378b322cdc2c94729a2be576a02cc7510e52016408b56b39b663a040c28efaad63056c963866f09a55aaeb5584d89fa720cc7e956118a36056c1eb96110f521fdcb5992caad5f143c1a4815b07ae5ac43d487f72d5d5ace33784d8ad63154cb0856af89b219bc62f51b98d660e3c31391b8ad5b059497b550f824e543ab55c7fb0ec206aab54c63127e55a9e16d81bf04854f9e30a93e6ad4b1944b4f8652ad47430c1849618ad4314c4273569f81ee10aa204c0c508115a762878b56aa1f03146b653bf8d5e4efa5a8c59f16a14efea8793bea373167c8dc569b8a1a140c5815699a07244a2aecc25901b60952ad3c1652b4e4a5a8a3c1450366451c17f53078d5e576498393bead2f0d342f552d38a224b4ab4ac8710e5e5a2627c924eacbb2ba4b20d29f16bd4236316851d21194586117903e8bd71c4c38885eb22c1584611a9576aab7556c26c560786ae232aaeac6bb0e2955662f08658aa3721d496954ef8c2a438432b475b81fa04dc3ad53a3836a0d8a334c62b07a620cc3d488750cd20c7a3f2c7e508f5108e14984230c814bae30f8712a41b08bc141c28f05050a162ce8284a30b08c419d951aa2c7049c3ae50858a2e345a7e9c867249d397eb2b886696771aecb0848e1a202420c4704b398c5a575259bc3c304461792598c64b0c212ca60fa834f1ee91c961ab87390c0a1c9258fd0d124f52c5628a94ef22c52c261a6835315712ad635186f293fb1a844fe4a63a0724aba4fec6330d86397a48ec7fd0b75246e0c58dd2899f08e4aac43f387820e82116c22d16521a8c59c911d10ce1f545d08b08845b461458f84fb08822ca448d891d156a2cdc26789fd07e608e4116860f09da1fb4311842108ca2ca427c837f070e2cc42a9908516110fce55a8b37099e27f45949185163e13ec21084f914c62cc41f9924e94c72ca427c8421230a2c7c27d891b123a5974531869d07e641c2267cab5166e2ca42109185163e13ec220891b123a13e458a8a6308ca0fcc88e924f16722cc49408387056a133a58ac4f909f60cf42148fd287e721a439988670f961104230846509520dfc2a483f309fa4e8a55ad185163e13ec59492eb167618cc55a834f165213e48c28b1f103a2c5428581271fd240949068eaaa75f0a7cae152eb89f21c2c1aa9640a30b4614b4452e789e6199c32e904d0f0d4a862799283a1ea4b9c38887f90cce58aa8c2d18516722ca4584841124f644bc3e85185965213cc28286a3230a2cdc941862325422c5489e90e30fee))))) (q (q (q (ReplayFast.packedGroup 6 0x245427e84a9245624925ddc92d170608b23c4c6b10f112ede31596789763474c36e4ba7922a13f42549228972f16741164b838c6a1b24aba4b6d8b8655f24e1c04128d5270610d90c289c3270427089c29527014402a84a6928b25144a180329387270c2889608938713f44e289c315252d7e3419542967b1df411649c189c22cfc2928b0a89c32d7c1ab8b3d09c205944e044e189c2143c2908b8089c313842858b4889c313f44c5898d09c12cf659e958f162d2d7e585850f16552cf62908b0a965b419c62f43d987b2136257dc355293d2ba602a9490954b14142888baa9527059442e44e182ca4fc226bc4d7174e13ec5b680170852138251fc7a52a720a1a4e0d5a90c064f424dfc2af22c5138620884f9202d135e00b84d70a022db226bc4e1154a26fc51f84d70d3a005c27a89c106722cf411d8357225a056493984d5145b1fe443488789383005c27a89c1167a08ec1ab912d02b249cc9d584d493831a740ad91f0937f1384552801709ea4a4c433833d045e2db49d6866b2aed13864e089bf145a2a4c59e84d705660d5c197815d02c2499401987390c1217f435590572632492483c8309070e494c84c92ad251a1b2c9af44d797a6138487a84d6952728b451f8a93068a2bea549c33b0462005c27a870710be4404841831f0cde41d45b64a2d945a0564a8f815b167928b64e089bf264249a45e340b38c5202ca4cac33b04620d2c316871493274404335907493230894153487989ee1c02334c345250d10361eb952921a21032313c17f1b8516ee97f836a89c30d4c57d44d786622db225ac12722f50dbe35e836e86671aac37e860707ba5602088c6fd2b0613ba00bc4d7172e13ec088815915d2005c59682350666135c5cb84b50ebe20d43d487f1218e21e4b208bbf16be0314317828703ea2edc92284fd0a4e06ac0938b8289031a04271871c82230ccc26b8b97096a1d7c00b8b2d132a26443138b5f0b762a4c355848107b60f74a5d8235018a03345fb92b903de5484227951d006613f427081ad022204740d445bb866616ea313c4d728ea2e5a240ca2d002e2cb419d82310c4e135c5cb8017165a26544c884470e7a13b45af84fd0a4e0f6c1ee8bbf29760d3424086690aaa2eda313c017165a28b419d84d7172e110426b8b97002e2cb41188995132213a427683db07ba2d7c29894bb21322ba45db91670aaa189cb14498fa74e255683392ae90b7146c26a4323846a450c8758322907f154c88b91e68e6f1cdc19248138cd6197c332866d2111135e27b83d5096a1fe400b8b2d02b6135c26a47fd8ab2155c2f045bb802e541c5964281817609a211bc017165a0a0419c833b152628b42dd8236864f5a6442f42378502005c596833915262ec434d8bbf15d21aec15782370d560c9c5cb8441272613ec23283c728be58d44274281977e08dc140474390224b62140cbbf05022efc00b8b2d0e2a005c11a8b2c8e2b432438a866326391c56387865d219116ee4ca8991264112d600b8b2d10ee12d45dd8ae90b762efc1a393e48b771c545cb8017165a16ec19d8a2d06722a4c4348995132213dc927932117611c5638a8017165a16ec19c8a93132a264427d86ab2726110417182db08ca0ad418583c7089e149c2644715802e2cb42dd833915261aac19d8a2d10d2204c0e581e317621a6c927856709e20dfc27b91bf172d16ee3d58017165a459457445778cc60c92291c4f70e1112d640f87ab002e2cb411a8ae9055e0d0cb5a8a2d0c2a0a7c2918bbf0c66194c2cd877d176e574c5d88b5f0c5e12d2291c017165a2ba41a187ab055e5ad4516883502b221dc31686bb0e2a13f42dd8b970a460a7c30a84470aed16ee43b8017165a2ba41a186bb2c4a2d7a2bbc4ef0c1e180caee452397064abc5af44b58aa60f4c3a142818c562d7a125c5990b260ddca3e40b3868645940fa90eb0501005e4ca8991002e28b419980b326f62ba42918bbf06ae0cbc15984b5152620fc19e824a8a47005c5168ae90a462edc42d8b5e8a4702cc57486bb0c5a005c516822f26f626544c885771762154cb2e887510e62044419918d07a216ec54986ab05664ac488a8b830c0a148c4aa93f30b2a1a043fe49558d561e8c861821b05b91ff60598ae9024e0acc88a82410d56005c5d8937b066626544c8859b0ee60b7417982ef0cc6158c1bf837d2bfa00ca3b9c22303cd148e0598ae90b762a4c1598991132a1aac9588b83024e148cb2e887322ba1aec385838d08f610dc5cb853110b916ee059965d10ea431c4088873002e28b42bb8bb10aa62ba435d899513220aac34f92d91092166c2dd87730d9a2e0c21b902f172d1dce1998017145a20bc4aa45bb8aee2ec434f8017145a02ccb2e8875102207342b392d9076a2ba41558873231a431c2bf86bb26f60ccc4c9898f03de430c3b9883d05e20bb410080c10b7604ec3fe45778166005c5168333132a2644b2e8875218e336c54986ab05664ac4a96895501660acc88a82410c0a17f44c889950d564dec2de857720ee1e8c41785950d020dcc088803299b718b4b2e887519b6348414495d29a43184c2de90c723ae005c516822f06660a040f7882f0ce615dc0e5833d04a9336eb2e8875218e005c516833312ab2eec9748b5e907f4dec197912d0cf61a0c15d85fd0c0a09048e293f306e600ca3b9cae90d76) (ReplayFast.packedGroup 6 0x15742ad838b012204040818b62820332b480980af18922ff422b8c971896311c06b80470201040e0fd8c3e8203050c01c83ab0d36493c7688865041e51340398015020604043e283932ac251ea64bc5570ab64ec2057ccad0c0e02fc06b80470086182434685570bee15742ad8677231e3b8c22b816d015e44541c5807d01220f2401980fb17fe320c8df826e97ff1a342ab85590aba079c98c8bff192e3164a2681fb1c55325e8028c97193a083ca264bff97ae30145ff825313a20ce44f951bf86c20b7a8c7c1711dc5404e65684f11dc5401616789d194b20cec4e84ee38aae156c771838a9e7f15643ba4f2799c23c9c6644cc1a31e235265accc107fe32d2748c69b2009385e0a592ec86f70144083837a9c0710042028cb09a9f005c648c5570ab2501a1bdc55d0ab600fc1bd4c778132036c05a4c19812e02d25f6c2290dda353a5e8c04b04121caa5e7c68d0cee0b7c98d49cb84a64c12063c5ff0bee46fc0638652920f167c2ce84d69157272c0be817f17d91e364558bd1179e19fc33b878d0de21bcc1e789070aae2bcc304868d0bee15641b6815318a230642ef4c518bfe17dc32b80f5270d2f3e5e8855711562bcc3c685ff0c121a342fb8677179e194c32b8d4f1833088c13582dd13e2380c52b4bd191561e3433f868d0aae157433b8bd10de22e5c113829f03ce0b7462a8a5697a319dc2ab878d0d1a15746508bcf053e0a8c4f881e7067a0b7452b4bcf8ab22be42ab8af31d222bfa5cbc67f0aae156433b8e170de12bf62ac855d043207ea551c11b148301341d7925e939730640c88bf0937b0abc496c2310e0922ae2ac855d03fe31cc45581f50ab226ec4de8c64915724b42ac855d03fe22ac639492d939607d4650878d0ab20ce449649cb8ab215740ff8c72925b437455148ab83ea08b23c6c92d19c232e449685ff0c12155c2fb8559172e1e343299287179e2bf418681f5281231441358a408f1b2e5c17986090d1a1564144835b20a6272c3c68bcf15fa2cfc35f8629068654f23c6c2252546055418b868d0c120d6c82982890bee24b417985ff0aae194414f82a5006a0f2c8b989ad115632443c649cb844a4a8c0aa892d0bfe1a342ab85f70ab219dc18695a5250e194415283cb22e6272c4d64b9797a20c34809855d0aae0c4c0f486090d1a156463b835b20a6328419c8b97166931de30485f704d63cfc958833d18ed319e0fa8c66a5630a3c79f52a3925a19fc33b86ef254619dc3458463125a17dc2ff90ff0ca14a8e9438ce0822f4c2425c87e91232045ca168c10987f30fc621528797a2155c2ac84d72cb22f3a939d27307760ee465e5273a616334a87fc5570ab64e0a61fcc3f0b02312a63fcc7f19c13b4634d94a3249d32e62ac855d27f931fe6398581197126f648381f513792f266708cad0ac23172520cbc914822a9a632c6090d1a43fa5e2c34314d128f652b8339157524b649685590aba08a40fd8a3d061a4fec5e2927318ca32942ab8559079a3b44327827918fd31962ac855d045207ec6394bc58d1a155c2ac8bb917662bac54a81f518ca31441a181cd165e495c5174a3d925a18242fb830d06b64fec1358a3d0ab2157411481fb178a07d46394bc58aae2bcc49686090bee0c341ad93fb14ae09ac62e81cd13e128f62ab8559178a2a8c7018a3ca4e724b418693fb0dda182434685f719aa0d84829826b23423282496c5590aae176c1148d4f0bc20f3c17985ff0c121a342fb95410cae0a241b0835b19aa414c00b8a2f17722cbc57586b1055e08c431481f5068654ea46dc77704b11e3646d878d125948ae1e791d2a3cb08a46a751d3844e1ff28e2c5570aba3c128d0d1a119230cf419d8a6897bb2f7464883ed1929305e60b8bef030a30a28dfc5590aba0a8c0fd485b87ae216a8bbc67f0cee1bca8b1c64f06d9319e628856118cd446e26f852ea22f12a423149cb937a167c4e550ffa9664452809c5570ab2404a875c2cd26f14376346867705bd432627f90e2a0ab00ec106919ca05f13dc27c8b989387088c4e183cf2545404e54e859d15454016ad085629fff051c8ce4fc3855a0ce41684f6598ba31fc1278be8818f08740634bd18ab22f4279fc5570ab255fa5e8cf3f0b5216745e84f3f8aae1564aa28bca9e4f18ec63f4f05843e079a520c1cd1481380e0e68c5c8f1b0ab434f8231039a380c3c682d09dc71a2c33b83c708c13a462cf95d69c2f1bcc1e790809c031bcc6e0c3cf0bbd36d616582cd1e7d36761e584309a9f0f343fe4d358bfa18143294d218d5656948f24cdb879645da5fbcf1f202e14fc8124bd39e3e407c2a39016978f15142a19010977f12f4377481b8bba206c42a4bbb8d2a16849e487008bb3175c2ec8092924b404c6e883ff2009243e6e684052001242e80c900907fe3752401c915100601540288bbb121e2efc496890b088e129c36686c7045a249446f869506a237fa485cbbb121e2efc49684a9121613e4484949920a92efe401807700aa01f45c18bbf045a2484484843108322f1c4858507071e3ffa5e3c6cb088e2a4a5dfc07900fa53d426486cb087e2a4a5ddc4a9121214042088ba789ea2e9cafc4803900624225d3d10d0e5e1e1c33088789007245427e84a9177e2e9c330865d097a10444858bc70a92200c3ff915d207211d439f838f17752f1e27c8914977f)) (q (ReplayFast.packedGroup 6 0x26f2649c1ef239d32461d48bfd80922ff2451c6c50b861bba44fc8a3239e227a447c88f0e7e222a4aec3d509ee443a498c70b12ba24c2644c2f505560b42643d139176d321601f80431a963ff41f6901a98fb073447a4c7188424f225dbc50d176d31b62d0899e98cb0204021808518c931ae210901a98cb117c9cf846498c7010402186a70c2615f262cc5532315314e1288f2c986b020402180850ce630d2621c043235130d634086cb0992118a5d3c421174d30ce8ac85f12d6115de0ad823106761414848857723e130ae0cc81911cb1308e6c481951ab50b8602186ab05c230863478464983f19cc340846498371a3c2314c0d9d664bec7274c0b8a164f3a604d3a90fe930160a28e1097631b2c98949c789e2271c35a80410d2a1c04432880f176124c64a6851f1261257628e851712b930061a6833924692fe628e852512652fd61de9584815302a40664be7806e011ca054be3a70a4c8ca214bdb80060dfc33b868b08c92f66001837f0d1619dc2314bd7a2d605ca5eac3c1073d25f64be80d901a62f54869941492fb034c98f8bf8872315642ad94aa82030f34080437b86e20e42107c0df0365045e07d8114800732b47688002815f0eac8a4406d875e452200ac11b123251b2001ccad192e083c001801519a6082465c8c6c802b000c107811700060054104820f195a43fc057837b18d6151c036437b9972083a036c06d00d208042ab855d197230045ec8e2b2812079c15f824512f90056001806d00d208041078cad21fe02bc2ab855d18fa304400a940903ce0afc122837b17ce25f6996946c86f7083c0018117802a155c2ae93031972318200accb91c55000e0018bdb196600540578cad21fe32f40708cd32846303401c934b181100560018cad21fe49cc0578559199e045c5f18015130a125c610936f18150056107811717ae000c5f18cad21fe49cc5f08cb3015e32b487f8cbd01c2155c2ad838b011e508c605807326de30fc3e29179184230cc00a92ed08d21044a3d4117815e32b462190ff000632f4070820f24e6155c2ad942318160e2c1de8be1187e05bc6194003995a43fc05781ad19aa32b487f927317b62fd42ab855b071601f4107837b015e051c021855918ca51446028c1b000624444be89830672167c65c811698372f847ff4bf5995a43fc0578bf5263e5052604c767036602ba5ebc039006e2f5a5f0ccb918ad2f6e79f8cac86f732b42ac8775015e051c65690ff18fa0dec5f38cc501c249cc65b804d006e1cac48c820f092630442348c092a06053407d812e86f732dc02680af195a43fc66280e118fa051c9398c1100720dea107ccad21fe49cc05785570ab6308c1078c1f17b6334c6628be718fa0384608838b00720ef465b804d06f7124c3958c0912320deca2a8c3897b732b41078c1f015e308c87f92730aae156c5f08c89190e2f6c601854701c200e41c583bd190a0134249872b08e2246460d945506f630aa5f0cc43195a083c60f867f0cee1bd40578c2321fe49cc2ab855b09f60e2c1de8c5317c232f46068be301c205bc8bc80ff18692f86278868d0cee1b5c00b853d0a8e302c5f08cb102de30cc64a82df01fe0b2c544932508d6433a629ccad0aae156c33b838b077a43fc33f86f5015e01346598cb10a8e316261fc0ff22f1083e30485570bee15642ae8201187e0854107820918a6318c78681e6987f08042ac855d191a081c0fd8c70983f307c05780d9195a43fc9398c3f28a2304261fccad21fe30fc60f80af01b200dc61192731e7e523c6424c3f983e19fc33b86f5187e31646064c3f983e02bc33f86770dea308c65690ff24e63cfc61f8c598dae005a61fcc3f1965307e0578c23195a43fc9398559199e31f46058c1f1912085461f8cb3130a125c9b78c20987f085405780d9006e155c2ae804d26961cac3a389192a06046ca67800f057e316499d80b4983f02bc6568c4321fe31f46058ccf01b200dc61192730a8e321c36b8215187e137c60f8cb1009a01cc3f784b708d214aa60fc0af195a15644c2849726de307a61fc0af195a43fc06c8559186630fc07f804d22f131ee114910a98d311c42594c43995a155c2ad93b1195a43fc0578cbf0bfe17dc6214c57809a012c6344c478d2e48fa621d155002e19446488ce09847051c0a28c8897eb03845fa4c0999a6308c65b4bdf813a02940bc49078ab2505c5ef89070b522a7a057c0af189a4bf45fc4bdf8ab2503ca0b41038bfe155c2fb85590bb6474c32b40af995a02bc0818cad188615643ba8e03196a1a2c2ab855b0cee3b4423084fb02e20e2c048852f18122f7c06880d717c1302633f85ff06be1c7a5efc55d0aae17dc304826f03ce15643ba81fb17be0ffc635827b18f52f7e0238bdf196630246348c57188e324c01b83b702860b3c129917c9da3155c2ad83c70715310e87f8cac986303f4174937897ff143446a41038ab21dd462183ff020502be6568559015e2ffc3ba8c4297ff32b42ab855b270632b464b918f017e3cfc6048c4701ae011c02185570ab62f7c04b838b1dc601f404883c71966050c0b691df1862319407d932b17fe1d4c1228c498e9202d2623c559187f1dd465840af995a02bc87f8cc897fb04dcb2f41018aae15640804393875a534a081c5570ab64e0c62241018c9e4202057c0af195a0e3464b85570ab2) (q (ReplayFast.packedGroup 6 0x6421688dd07ce248c35a8237125201d41798083003a430c01a869b0aa61aac021886710ca45bc40788492a2610d4116955f0b36445c36f4075a566006201ac42d003200d403a91bd124501d621680350086006448b925d111201049b28613123e0a3c31186ab0af6166c46e86950d6a43ec9dd84f105e60b8201ac019046e020403f803f003a01040218083010a00d492e89ad2aae430c47782db10960a241a182f3061a545c4d1955f0c4621844cf403580320104021807526ca226419d88ef22ca1ea43f8882710d640f44d380351346188c14785f280eb00643558041008615e444c857b110a166c03a88a50d2a1ad416d82f318861b6c448885310531cbc43c407580322214157804100861aac2bd859b085a33142df80748af300648de85788be700644368683061a1aac31f859b0de115e619d801d0106430c45488390be620a41a191650fe221ac38186950af2269a414c8ef0c2623e22f9c0190d5608dc040807f0106021431c8623051e18fc2f9859b135a269caaf88289153419439791650e061a54480488f89e21c1a2bcc04100860064355857b0b364d9430986630d2a576c26b87a90b7e45bc47c877d136110b665e801887cf46f400c401b9bae3fb413f8f828033006400d894307ce108449b43e780320f9c445888f00fe021400d842d0af2010402188ad0af2006c03f8085085a22c441c872f115122c600c801b1286188c32043e78032006c4a186230af21a7403f8085085a00fc0218083048a08bc19e828f054e34a47ca8c7907e20f9c88c48ad9e8e38a41678fc691531a74381870107e222a200cc01b115a0064208898a8033006c2bc807f010a10b400c80c9116203146a982cf1b6d22c600d807f010a10b400c80c9008222c2456c07f010a006c21680190192010420988ad116303146c948ad9c6215e41678fd4915300fc0208cfb059e346244fc69d0e01223e144955691030d0ca8348618d7e54f22bcc8bd0036233c03f8019010a0324218949d1165006e11b803f0082010c425801b060a00d42fa857911b2220446193d30d3622b4458928909f222f22bcc0350bea00fc020884b0af208dc662833d11124f4c454457980860c1401f80411096007404190c3239e15e444288ef11e608bc31483e48af30aac041801d2186473c01a85f500860c1401f8041109618e411b85791152227c44c93d303ea01d479285611ecd15e6041801d218600d42fa8043060a08dc040807f007e01040428579135a32fc9e981f5122e347c792824f016515e602091ca803700fc020884b0102006c00e80830af2234c452833d21860c5c4808c63134e073409591d88af300fc020884b0102020c2bc8317115a220411b88d9007e01044308a6111620d5c1a7953690c3020c00e90c30102006c7d68f6d05d204ac7474579807e0104425808100360074041857921860c5c6318c352c0e218409589171112237419e81cd23b115e601f8041109615e2382c3490e0915e611b88a9046e0cf4040807f003a010404180852186241418b82f51e623d740e681f5135a15e44dd486191960d04a8340b3846a02ca414c82918d920fe34f92c4905316a42cf89b08eef3cbc69682531f2117ce02080432a6a15ea1f4c2cb1bf909de2cd90fa846f17cc27883e90c7201fc01f8041008602142198237084220a47a58d4304ee219c88e90712d121c1c70889a704a64974452427780fe02141f48639086600fc11b84211052350c0218ff507ce01047a58cc70c3e1ddc41388330c7a19042cd856129ca269c13b858e905308dc1f4861f0eee5a0402187c3225223923bbc4210082010c43a8871104e1cbc31e86412d12166c14494e52aae0a3c44c423787d2187c38580430eee08dc35187c3129e257462189608eef17cc27886af0d2a1c04768885e8be70fa431c808100fe020c04284330eee319435385e5190a20542f98016902b13e4b1b47778086117c25483e90d461f0c232844112621ddcb3f894f174e25323bbc87721ea1ccc9c589608be716a44bf43e9907e0fa4467869d0c5a262c838885f207217cc4ab86b919a917ce02187c319a50fa641f83e909ae1a544c5907110be40e45db894287d31aac41f862d00861f0c4ab895d188625ba1f2c33d0aa607341f4905907ca4a4c43391d7121a20ca1f2c3e507e2236c2f943e9867a202c40a87bf10521ddc432825907d24a4a41fcc631dc620fc44c886110e21cbcb44889490c3223c02187c3199e229241fc861008620fc701906b10be40e459c86af0d72269c3e18950907f08bc3168553107e0cf465a903f10e244a44564cb587a622ca41fc22f0c5a479c41f886707a6204465a83e720b222ca65ad1e710be40e4894886723ae08bc12c81cd115924361f3825890c33b8c6318cbd0c5a218444c89170e2b08bc19d871490c332f465a869b0aa61aac43088dd18861aec1a8904312193b8e01f804110952db63188b6c996b00fc020884b05b622141868cb48e2b0d2c38a4ed1a0722ce2708c6950d3a234a701cc6311853356284870c8af3184c2bc4cd389ae333e3578b38998b01048db8a608af301040218578997f010c18291cf133d32f635591ba996b1aac01f8041196a0c7483c88891096247a65ac03f0082135c42588a49967187c1a994f89963217c656d08320721444b4b4c958d56490a4dec3470676) (ReplayFast.packedGroup 6 0x1bca464c85522061cfa44ec0ef054d21fe1a8896e87f71bb41b643f588420fea12cc25910fe25ac1fa889d1306219c4088ce7133a1a9c49f803d00060cec19e822d11920acc4a988f1206610fc4bf89b884b3260c43391d707ea227401b803b045e096243fc98310ce475c1fa889d10fe00dc01d84fb19b609641188c430459260e1fa889d135e25ac66d870709f2260a4d7c3f5113a26bc116833b09ee1c1a4d7c3f5113a41ac46489530e021a5481a89b492a713d44c148f192a6415c159893f00720c2ca9888f1026203140938d4c87eb0fd44da893f13061f1e72f911c87eb0fd43e3480b8a4237523e3c9af127e03144c18419006e1f1c6a187cfa63e37323e3c037007a434c6e3933319e50fd614f893f006e00f43e7880b0f8e339c4ce85cd07e91f3e3e7893f1742260a1fac659081e0fd2673c03b007a159e34d856699b721fc19d822d19ab13ec6214cd3a84a0b3c3b787531219333e10282e9198f0b2c9bc40198032336a2ecc0190bb10cce00c833295d300645744cc580324fc24fec01913f932fe00c9320997b0064ac54cb58032580a42ec01910b932c600c9526906f006441b4c8580323a2a227c019089d31e600c952298db00648c44c65803252ea631c01922e9310e00c92308fdb00643f64c358032422a5fcc01927d1136e00c84da97c700649244bbf8032491a5dbc01922112ec600c91e2974f00648e84b5f803247a258ac0192055298600c8f38908b006442249c7803240b24dfc01922e526ee00c912a9363006485349ad803242a24d3c019213d00ce00c80328127006404949a3803218549ca496f83ea25ba4cfc037052f094414b498b84a2093467349819a72093c7a1497f8df656aa4b7c36f22064aba4b0c1fd24ea087437b47f380324924347924720a605641a087f292af1a2c34086870cf250024a8c63503f5253e00c83cb21b52536856819d0316396a4a1c345137d016601c8058926f18a487440af809a02ba498c34f25750e4e026839292530acc690440d8a261032191c349064524963478b5e92471a5c8dc491f8d722c5248bc503254111e634d847882cf02ac0b342e388260b8a125c6030495245628b927c8c171a5c305490d826e4df2482c0ff28510dee1d4837a8877149c5d843d988760f62480c6ab24a523e6355939691a710fc46948f380923ab2398c6b70e611e5630e879491df1afc8b848e78d5654b2472c69d2b3123762fd941e8c171abca8246078c0e182a32dc5030cb5236e00c83cf044e3ce2057c0e1015d236646c8f091e42068c6c548d991b23fac0c58dd491b3063c0c68dc4919f1cbc9c64327864e1c0245eceab1ba6061478f48b39d5606446e948ad82fe35a2454c17d1d55225e21f84bd0859213e427894b1152266a427c8971152213c44b893d2d2a22ca427c897109e22b445a869d242622ce28888d111c522b644b88a9809e13e4459484f912e13e445488ad009e213c459c4111166372a427c909109e0564a52860f117a223419d8cb10e0d22f60f193a105b60d840ba484f909e238a459c055202e0ffc80348a98566225c2ab88ad00a213e44548511116614c44978ea7024e238a459c6ab2ace238c35686c706a64ad434a89489153225c27c88ad0a1a22a429884472b4d225e4568939116614c422388bd1302234c00b86af2b8a21c439788d909521abcae28873101e21d4223862b00aa014c34a88cf0dba166c2cb89870aaa236c46095a709362454af1889691b70bd447648d9888e234c00b805500a2128c34188ed063a24549c99239118241ac44b48d380aa014425e86c70945230e0a381450db922f6292802500fa157c1c588bd095212f400b8697260e263446188cf8d5e4ef4ae248c380aa014c2cd859f0b22261a45ec44700aa014491b8673094522ce2928055009e242a458c18b030e35aa456c52f115a266c4bd894b0a0213cc45448ad8a5e01540278bf9115a242c81284f3126522b65fc852f00aa013c48589389153015402789248bbb44f486885dc914b1e04b404167803208fc0b3489983762f8a44ac48724ed22460a6812b026212649bf488b84a231da444c019211d221600c947890db34cc6a586d71a8921861b883a90701214e21f86c723551c1637f82b327b917ce04580890bc515e600c86810dde52b41149002885b1a8c2304407807200dc67a43e78c42209c3ea841324750c96407918d0d6a0bd4a7d82ed0b365552171c3d30c42101a16fc6c70d462efa16ec22f051e095211bc33704620ab40e6869f10ce219442f881123ae1e2c841905904aa57647e182d5064a0ed41088141187d070615582f5107d020e35582dc81031aac15b82e280ff1084af840758032024c8ba82270de1010e00c80f7211645d437840418c261734a6e403f8032014447340358d560d6c16d82df043e07040f3401d80323a2c1b4401980321aac00e82a92b49007601a869b003a020411a8705046e0104482801d00ea0cec01f8884808300641f386ab046e010c02095a500fe1a3c94684a9138d010600e80410676020a020c075003200d434d86ab00865694347803f08c6310c2548891112a1414914888a807f006435595a50d0600fc020955706b60b8638f80858bea18141384083803a00d48f3885f2106459200ec01d010313c403fc0190d56010c61095a4803b00749278034803b)))) (q (q (ReplayFast.packedGroup 6 0x419441a906102b256a450e47f3a48a28c40fa862910b24fac9db872d13f6285c1a08235055e1fca42cc6d1248a28c40fa8a330bb61684ab78f8322de49d40ff872710b20714a7d808313b11fce3f98a3e909308448ce433387b60cca3f9c0c514151f7e0b68ef08f0f084c249458386fe000a235c6b321ce203c966858308d61b62354c1e70612592a2f3c6970f7e203c2b286db03960bcc041447b85ea1ad436e4479a186086c10e86f0858f222467442c38d86232c8b48e010de10ac675083ed1a0d07c61118229010506c60d885e7058610fc27d81f117322cbc1588a950d3a0ce48cb909a85630b0c0d88b2f15d60abc27d8b990bce0b1c22a843f0d1e10d494080170d2a465c68b909b0fea0cec4248a2f0aa649745d941f18362179c16184fb03e21a7415890c916490ac627d82c30bce07c434e82c7086a13c4156833921121c2442f9101227a0d1457041f18362179c16382c309f6115434784f105621aa40f8928108f62eaa0f8c1b10bce0b1c16184550d161a0434384350cf213ec2788a8b14ae29a455384ff227a0abc21087f7220207c423c90cf104e1ffc8d08a9d0162153430b81ad20ee05cc2cd92c30c3618f2354c78725020c145458a5714d22a7415786a88f0f2eac554847b968244f43fc886908f51aa62a9869b2cd911ee927870717960cec3548a428563447434a84ab10ca217c40791010dba44f41799267151507c69d5913c836307c42f382c309f606c44bd913d0fee1f545d0894a83632f8c0f885e7058e0b0c27d8455087e1a3c2968957177e414c0b6834103622b8413ac1270a163ab20d8d13d0ff221a488e87f522ba463427f88f304ea0ac40938c0b122a1e946f08e8d1d320bbc09f81b1040e50bc165941a85632bfc81a893f14ad09d689e87f910d2198c43c41f18bce0b1c161845108aa10fc347843509f626644cb899b17322bac5f183d50a5a255c5df9053210a145c093815902da05bc0b083410fea378475196ab1cb2341474c89bb231a45740a383b3012e0304a2881b908f606cc0f883710ec60bc415882748bcf0b0c27d843f086a2dec5c285e714fe1a74516865b8a0a1e1a2f3c43f058613ec5bd8b85086a179c42f9101232e1e1a2f3c43f0d1e44749408b90858f0b0c21f84fb058e2dec5c292e7058e10fc16184fb29510cb61a188e4858f1974161843f09f60b1c5cc919721c50b1e16184fb0d822b8427f92e6858b1a3c94042c3887e13ec3f9832d05860b1435c88a514e90b16161832d0fe61f7c2288455087e1a0421a867909f613c416285e714ea142432d8a830d36493c163886510be2a1c8ae9039229e339c542465b860a2a1cb40842110ea209c91e939a8bd3275419d8a5c8bcf13c427d8679086a10fc22a87df0fe60cb416182c50cb61a6c9cc85e714f60c1453c45e78c5a2572162ca7d151217a44ae93990d36189426b8a9b1cbe2a82161c32d0fbe13ec21f843509e21a7416188c90bd22de4284907110be40e496a42c3865a13ec22a843f086a0b0c16286bb0d72229456542c58d3a13c432d82c50a120b1c838886510be40e438685e710920aac56e830515b10b1e9089680858b1a7432d8b7520e20c1442f8b77207244fc5ff8b4285871a74196843f086a13ec278924f10be40e41619681058a196c74542c5865a13c4927885f20720b0cb409101087e10d427d86bb2c562b2a161c4f1065a493c42f91010fe613ec228843f0d0210d433c82c30d761adc35c82c50dde170c56842c5ac562dda161c4f1249e217c81c855f0d3a196c23c82ab15ee3a2c284914f0e1a186c56d859305ca14b416282c3058e387a162cdfb058a3d0257bc4f108f2493c433881110ca1a742cd88f515ee0b1c710432d8fe61f7c27d8455087e10d4196801695ef482462c432d89e22bdc7868a81065a257434d861f151a0c145484f0d8d3a0cb438095f710bd2bde5b9911316891fce3ef868f0fe64a0400b47f38fbe1a3c94087f2914b140c97347f388aa10fc347843509f613c43f984d70c3e2324b3488a50d362bdc92e81db1e1a2de44ba8a230a1226ec88f833b164605845df4f0d89f61fcc26b84f1086a10fc464939895ef4e645ce48a58cb61c044528b789193197435c8b790bd3140c97385e88fe7115427d84f10fe62b7c4648b9d0d360c9a464c43f16f219e4ae5859b0b7a2e8c4648b548fe71a0421a86790a064b9c2f490f50d36453c386861b1dc61fcc57b914b045a397c5994af795e2397c57b4ee3aaea26da768c2ad18b1397e2de95ca8fbf13ec21f8e5f1da213c43ef869524211f7e34a843509e23b8c3ef904a9dc71cfc27d8b4e8fbf1f7c34a86af0956142423b9241236a1c42768cb73223a217c81c8e8baa022b2a72fc4f1086a4942714d63b08c1384625e8016978b189430f903080b30d445e2400b81fe43aa004c00d001600240038059265d380e04182b52185372e07e9428906700dc06d914887c7209c1f188329b27155c35086909a53185ca6e4d2186ca347e10f80829a331aec36384bd19d210fc16f82f30b360bbc08e918299eb1b142df86a10de1339e3628b6d0b860e3437784a908e9336e5998a6725b228024dcc1490e7526d605080bc935f0acc354499d851e552a4c1c35711ed25be1ab929927a525ae0db81b50bb1254e2e6865087eb00dc01e83f4927f1a7443c48f18d86) (q (ReplayFast.packedGroup 6 0x4d5c9998cc38796118a645c0551915326e144863917fa0e9c9ab8a1702fa4272549ca932c2d322e0bd8c8b02e9326624b813299171a3c355816f013e11941b98c64952730dc5494c6f8d5605c4714948524e130de3d182da95273efc54982891e8e0afc71c8be505d23e0a616c14b183b23e40954be582824ddc08d4a93836a23e40958eae94bb185c422c6a120ed14262848a5c8cfb053c264434b9eb2464c651834b108a041c7b3812a8ceb06dc04945f9861234821a5ccc30cea3d9c343867d15260d2c6618cd902e219d47b386870cfa2a4c37d86890dfe499c61680f3162a024c8d0821f043214447a88be5191630dc6078c6f04a622621a5ccd902e21bec30685f90dfe0d8413781b706ba0d2c04946758d0e19f433a83bd2b3919d633a8a3e908b330c66c8c1d0cfa1a1c25384a11ece05c44228c2d0c1a17e466c817104de1bec37f81b706ba2ba41a5c30906964682616c60d0bf209bc37d86890dfe499c8d0851119bd21166618cd902e2307433e8687094e12841e08a930df61a2430685f90dfe2114530821f24ce09c48d0835f069530766618c1d193614dc64c4c1d82da326c60e8195185933667b08cd88697329c1a58cde9ecf1a1c33e814b02a612827b0c53719bd330e661851119861bf437d8f5d8a0a5a721a5c6fd0dfe140c1a58351155d3d666658c4f0a7e337a12cc58104b13d5613095509afb012c0238d7c9e8f3d1c7aa8213040a3d827aacf471eaa08247c54f47840e08541088f589e833d8c1028f8c9dc3082410a8ee09df33ba41038ef89a2306f485c4d0d9a1a081c6884f3f85960cfa79cc61109ca4b0a3dbc7b710c13cb60a290549e4b053c5744f0d84c253aa751d56d06361d543da833e9d330aec4924e3b85f20bbc09e86dc9b1f38fc75981851ae5303660681970302064c6ad4c0d981a05fc0be8d629857308c615817d030635aa611cd8f1856308a6c7cd6f1c76067c75c498b9316368467582531b1d3a2eb4980b49a7f05048bc43f187e23a2c6a383eb1a7d3a2e1f683ef1ff10fc67fa8d4307e2405a200c90b08020ff46e44e5f9aae0ffc7174981841a084479747778eee105e20b89809c3f355c6f281911bc51e5e0fa8521071e1e5a704c83b2bc13806341867b248537fe0778990863f0cec1189069063d37ee3608d91886e13dca024d378d3a37fa695c15101ea221268dc5570c2e184268bc231067641fa51fc43f0976118a3cbc0c50c5e1e9451f87970be259c200cc04f003134161e2935a99f719ec347845c99ef050c0a381491bd1339e01c9412998b15c4a5c933c9983039ca1a839c98b303c41e2842a8b1706f42c583c90ae21c9ca2f961c98a7026c17a84d6985705fc6154bbf811a57ea53cc02914f1226e44d8bbe83f707140fd4c0b823a21f40be81851aed2b46a5684628d6f1aec35b86b915a12ffe2a38ed294eb0ab453a4a33884228ca5dfc35514052dd62a38e3095ef03a40494adb95b633ec06d8e0895b703740718cf69597398c6ca81851dbd2a762fa859895373bec7dc85471f6d2a0e2b893b294ff0dfc9d88003238529e601382bc94eb0aac5584515a0ce4baa10ec053043a024a284c5150a06142453a45159502145453b4a5d952a2a2c27f8a7e946f34dc51b824d04a634aa51bcc531a3528d69b090189467104c5044a3184a615841434a2d811602441534a278d8e59d250ec07f25c62caa50bcec31da618ec76e498b931636441278cee881b0e3c2064a0b955a2aac40d8ab093d71b1c4f549fb8a7e14f480849ebab261bba44dc34b113527664ec8b2f06862baa4ecc34b2bdd266e1a7834906aa2aea4ccc50f0a162d324cbc511217d24fe8cb893e92f700ac0188242927f33048c88b9891370d0c4f844d587aa13cc26a45a386820da2143ca27050e287449f89fb113633521b7c8770e6641ea143c4f306de0d0414385a3146d257634e8339167524fe1438a37127e289c4bd8871119e2764186895c92f70a1c51b950113d52576355926705b61a0c15a87730de124fe51a831d13d5245628892ea91e70d34288815b208923261ed83dd0065208615a81e686df0dbc27c8a2686df27ac1b789fb050e28dc1a38fe9144e0a1c51b85a309f628722d1c50325050dbe51384f9050e28dc4f586bb1136168c50e836f198a4a3c27e89d90d3a41c442f90390e1a18ac50545a3850e28dc4f586bb0b46056494789d90d3a2fcc1438351146d168e1438a370d760d4498b436f93d60a1c51b83530a223fa426f8fea83a306ec10181d126464ce2143ca0b119228c41438a1d13d607d41a780c50b4627ec1ab8f75114a3712143c9eb03ea1afc314828709fa149c50b8a0b024e0dbc1c787e5104219bc3cc8930919327ac143916906ae27ec11a82af11e60e3448a8a1d0a4e23245058a1703de0314093955f07860e74015802f019a04cc6b6491593d60abc11a834f050e13f483087a90faa585450548f393d627ec15782350c6a1b248918599005200b40f788c9143a05a40ad8a0b114a03146bd48c993d60d3c14385271416285c31780c5147d168e0fa8629069e08d415785a320c1229606680cb0052216604490c28fe715fc0fa92751b3e47b406680cb1d7e009c04380e70256558a143c9eb248a28c431481f50fe628d436192a50e3a0d041ab8a0b0c0627ec0628235055e0a1c51f8779142e) (ReplayFast.packedGroup 6 0x18e421883cf268a4d340aa834b0d060adc15a82d721860a5422b84c90afa17d421493f3196a2ba405b80f9014a05ca14ac6ab08ca05ec1c38294869710c403480070026115c1a540138c72001c355801308c910c60038069051218e494693352cd20acc1e49517070e08a4827933506d20c2c14a817318d20d6214ac683086201dc14a44318792442ca31957521c202f21a5c155079e132431c93450abe4d3415f93dd195e3054627813f02361d4c3de820f10c232ec2418429069501a62188068886701dc6324069800e377467488f9192e131c09786d10c720b6c11183cf20ae0a2435582bf06da19d4681804f0bbe15c4232817102da330c734828900d22b6c1c084329cd3013c3688e1f051e0a441c08ff49a63383c6988dad1cd239fa7face151d0234cc7348db29f8f04ec6f14f95927e3fec80c83ed1a91377631c8007192e0b6c11183cf20ae0a242f18d038cea2e0cb0d4ce39d023b140c88db298d73b4c6358f168ceb0db40a9867499974cd42324c978d56325c3798c9b8d06499a64bc4310c72001c946933505b531e60b991ed01f131be37d8635298631e2634c6fb0452325c1e49335209e545cb348b830c6a15ac1c394c318c926c609f8ddc870305049ba8306852b02dc632411380ee2e9a085d27108be1a3c009d3352cd100262f18b830125001e14482bf2916004c50b8007001218ec71880ff02321d4c3a4838080130afc6a58e3901fe04643a9874911163f82003d48b00260a2450b80070012054415f817101da26c431d82131c623f5401c80ff02321d4c3b7810b1d4204dc0898c6904422ba4800829500d931a67ea8e310d5659a46818f4a822726c431d948b1c62042c7508137009200e40048fd50426004c1448a17000e0afc80883bb02260a5614a8ea306ba3f92085c2bf136218eca458e3100260a2450b80ff02321d4c3b7800902e2001c0288c9b18d208840858c6e98d33f54718966919c63d2a4d8c00901da05c4a4580130512285c0038151057e38e407f81190ea61dbc6348ccb2036038c8138eaf1f2a0884574900b07560fac5fe8ffd040a0f1c4d84f959fc238e435596691ea6340e347824d284a38a44d8c9b123f5332e63482bf291638e40098289142e03fc08c87530ede00240b8800700a2332c8138d03044252141e383eb1ff9340e7f08e392cd23d4c671c2b5049a50944e091fa9997522c80d4c69857e522c71c80130512285c07f81190eae1fbc00480ed02e2001c0a8927108be1a3cb3482211546332c80d90272046402c757854102860edc6344ccb801205c464dd271087e11149eb4aa380aa0ef40494013800e00240a8948b02da05ac551863b042638c46a18fd501b6094478c8ea117fa3a2c1d383af0b56025c80080131b9a01547a580e70442024a551cd4b20360fbc813400980122a8c0b94c6b82fa3a82551d48b213a0a240048a17000e2a8c31d8e311996332410980df0d56326c0c18ea111224062551d09d0512285c67086ab02fa060c6718eaf112240a2004d48b213a340c5518c6b0c7638c409f8d430426037c15f817b1faa115c1288ff500120ed46734c6b857e31aa551d48b213a340c35582bf02de3e547e3863b1c62405c5518539200240641e0848306f13f1e80d8545204d3e5684e8f950c76083c7184f95a13a083c71c4e41830a3902743c24d11e9340ea4582bf1f2a3f1c84e8c6b0c76084c71890110776340a635d09d1c7231ac1074d03827e046c3a9803901be2ff48a48e871a0609440044fc7800e3e547e1d20302e5160e355930f0b064dfa7cad48b000e0a2435582bf1f2a427450b8ff91f8e3f0a7fcc0df0c76084c7189011027e0eec61f931f00b53f1e84e8e3919c2083c0c18a3519c622427e1c17d1d5d3e56a4582bf02de49c422f843f245a3e5431d909d1c624004551c0390426037c09f8aa29f2b522c15f8e39213a083c7ca85450a8e40727cad0150a86403a72ac0531ca93e2e08d890d02863a926a0cd071e1e35026b2c0471ac93d6606a80db19c904a607e81289e1f0ebc5fe4379a45a0e741bc84649cdf3abc0c28dd69cdb0944734c0971d1539566328033037a59a26efc18d030a37826eec143026e3952690c139028e377a680c18503163772676cde3030a355a645d521017226ea61bc0f51b3a2f9607a960108bd2a4e07a81511b3a49c422f868f08860f14b34838b0442126ca3194c4800f001c549863b29163eda036c04d00d910ce06a80db19d9083e09f811b216e083a218c68f24cd005609f8014870318ec1448d431faa222c50b40079526084c31d82890d560afc31c92670d1e3e2c5f28007001a033c1b68c2d186e10cc645400d857e050408d87550f420c1c2d986d70b521d4c3de891900723d848a48bd1001a0e041b68c2d186e39bc22b8e68800f2a4c15f82131f162f94933868f0c760a2435586391c52001c067843106da30b461b8c8b9d420ba47bd400795263d647c592670d1e1aac23282bf0426050408d87550f420c1c2d987530e92246401c863b0c723d848a48bd1009a001c6458d21266630b461b8d011cce094405a4c8ba4ce322c6168c371cd9322e6458f0e9f172a4c31d82890c72499c34786ab06da38c4661c1b7086710ccb008cc29ecf0eeca0e4f6182362ff43aa85b3290d3d660d696169aa3061c6a84d218d5605ec999846499b3))) (q (ReplayFast.packedGroup 6 0x59a2203c0670616340c077835b00d205bc1b08639054e098404082c3007e12ec09742c3981a25346c74067984a019a0f0c93f0a5a406449f852d03c23ef48148ead1c6e03740a082151ec1019e1618407185a0d7c034816d02e206dc68182bf0c720a9c12285ad00ce379471181971aa5019e0338d310282046c3a98749283202d404b8d7480cf019c54980d11b7e3a8c6db45ad9a1234ec0cb8cf08587101c68181b706be01a40b8845709f61aac31c85ad079e0a9c92e85e5058612f42958f948b5b101c0da8d03036e2ba4616835f00d205b40b884570c720a9c1228e1f057e178c01c8c370b59178e06e81e0880f499c15a86830d1201a427d905705b623e486e8d0308ae0afcb0c83671bba05cc47d8d51080e31bc47d83cf0bc5098e13186188bc70b6c68186ab0c7205a41ac802b003e178c6c68b15006a15b4961871b192d31be15f961911f6392c20345e38bca178c2b68c6e880f32ec2038d7d1a1637646f68de91bd6379c09d82e90762081c39d4d0b9a16046c3a98e511a1a3b9c7298e651de939467288ef31dca399607e82e9040e4de2686d49307da34326a8c8fb2c320afc6a88e6519fa38c41f68e2c9ccb23ec725ccbb002a10846574d519976101c6f98d0b023624646a84ddd8c72369e130889c98d303846344d519e1635f45e1872a9a9b01440a792ed0976024a685c141027e04dc7254bc39dc23be22dac4331f3516b602d8ff50282046c3a99149042a342a2d2c5b50b5a16945e14c199a8630646e64d0b9a960fb47fe4be587da02d404b8dc68027362c68a809700252bde0278af6886734b4085c3ed1f2d039601c83b917fa2f447324069800e18e4034810b093603949388d510d1e05ec933836117ca3532072c63908660f2c8ad80e48867042c6ef80690936001c35580e5036a06dc2198d010d1e1a0421f844124ce083c296893f1f4510ce0db81b51bbe126c355836106be369c82b926711f205e4341868f0de238a4264946314c205a4a50884e81cb042c034849b02f602ec6ef8d0b03ae369c35584331bba38a40728e5582aa0db2219c10b00d2126c0bd80bb1bbe369c0ba800708660db26efc1dd06120b6a6eec04f17be26ea6d3c2611a15354605c927108be110c2228e55071601f46454d0b8d5659a416d868f02aa34062328e292992024a181c2e9060530de61b901b075e400261bc3b90756402a0f0cd3d1a0e064c685410b821618e461b810b03c2001c31c8d511a02001c6964d51836e340c1534d4d9a0234b26a0c0d101ba3692689d3390236050c73b4d0f832239d2681c21f044a0b6a680cf9b07de3e82675cd4319e6352c06b8d409527034406e8d7483c3042c034863902d603b40da81e119d6340c5498d009a070d84003939324e24d4c21f8d029a03042c07681b503c233ac1b0816b000e1aac6808e2909761a042208d0392ae083c29680b69a03042c0da80ed03c205ac0348ceb06c2285c1ae928f000e024c40183611f220c6c84b4ceb8d56499c3478e2919cb518c05e41e18d5602441a583090d1e0b6c23281e129d9044e0898d7f01a2343a65dccbb19d6037406b8ce499d7344c0688d849977036407080d319e1042e65d810a99973aec6c581911cb532ee0448ba68217042c0bd4cb5830a06246d34caf9b9a06147504c979bbe35340c48d548867480c2184387a6b22e9a072c04f01ca024a085d3150216001c219843102ea027c1c386391bfd31a60698dcc97d733b46f94adb9dda4c346d24a9d8b425702219d43902e90e1e35582db24ce1a3c15a846503ce0e1c2198ba6946734046a88d4c86970c2493342c59afe39240cf8eee822703640698cea821749c4347845f02f605d4b34809f0226042c0458ba68217110c4dd81db071501a6355863900d2225c085834b02f605e416286ed079e131c82b929d05b6499c47c82230d1e11942ef81b728c6024c0b48b83274a5a82162c2c524e10d2e35580bb06961bb41e784c7253a0b6c93382230d1e024c232802527610d2e938845f0d1e110c99e96688217042c03442958d36598a085c6ab061a4a0416d868f056a11942b8877280d318e414a810b00d24d140aa925d197e114c03b834a935b0f3c2644295935a18e4185810b079e4e7c085934d268a0c2c11486ab08ca4cd414a81b706950a56b348c85052926b631c8068886336a477881851cf902de7618e7d032a3e8a034c6ab24ce0b6c3478cca800f01a41868006802734546f98e8b1cb500261e4837317ea16fc1cf4007800e01a4004843f00260f3c0aa84c880270024220843f0d0201a400981b1016e083e1ae95ce816f002400981b10c72001c05b85db0d1e59a42b6806923fe01f40ed89bb0862115492e83cd05120afc1b4871b041e1a1e1478a32841f3c5c80c8e3113f6083a05bc0b7001110c63458687014256ea05bc1b1248a110421f852a8027001c31c810a8013001c03482290d5618e405b815100261a0c16b81b7134e0d2c0049345269a115c4d68a9d0af90026034801305ae0a2405b8639000e054411481b7069605c413486ab198613ec4d382b702561a0c94684a307924db48858009127e14b43bb890b11190d2e11486ab24e211947149345269a0e1c993910b0012213a009c0b700d2001c3558639002605c46619669266a118c1e7934d26a22fac9ee40b7800e01a411482890d56) (q (ReplayFast.packedGroup 6 0x1e42644e539ca63832734c3cb24c61322732d31f1995394e71c863b1c6139260bf8dc49bef1c7cae7860328e935fe80b8fa10c76409a665cccb1afe35ec0c28e469aff05fc0be8d6c9abf35fc0bf817d1abd35fe6bf81911c9136160748074915322a478f4c0b9ca636140c88eb4915b3a847188c3717f922a64548ed890fb37dc60588ad10f9177e04994650bbe008c15e8d928b97172c0494e61a13a3bc2667c0fd199d394604f80bc9c97166489181c521312086933882105b5390e8d794dd24664d02711cc6524cd38662108a5e9c1f075c0194d0b8092342a6fbcc0b1c8537b6a928cec92a306f44a84deb82aa0c5a6f4c09126b9379e1138af69bbb051486042718bee18241384db788825494b214da584ba09943084d978842104c5ac4d8f8bee18241374d7d8bf649fa6b8c5f52b9935764dd8d5c9acb0f041d144cd8d4e13326aec6a7099a00ca6a9c6a726e5343e7608d0f1b49099e476841911c5097e133825e9aa3131435189471a5207640ef934128ca0af2229c45317860e2a54bc6392c9216a454b4d4d957256e452a4d418672280269dc03313760df2686cd3b1a1a38641668f3a9a77343416582c91bed34c619c8d13867a27ca61fc13f187d34367998e0f059e3e9a023c04d0096011c6cb4cf9807200f401b8cf883f7086c0fd4d0b809a3592481c52b120651d2684c639084256ba046c3cf0bca48740468cea9a0b149c0b44cf7840207f47a34cf187be33b6015955299d70f0485a4cc381220c5a64bc4830b31322e74b8ea90ac23982637d5511eaa496a610c67b1841186630c8242981b111422095bc97af0e7c5e1c55b23852b6e5168bbf09912b2e1e593569547064c75840678092019a070c0e107724672300c03d01c21802034c04900d1294605d80929483011c04b803723361d1c14780b493f7530c0194601876246722d2c20d059a0e022c1c21107070b2c1c0411994f205a204ec58114a101a6026804b1cd5019e02580471ab9003602982190125001e31c82bf000e01a40098067013a0034214838303624a342c1817101ce052c6168adb25fe04ac184936d01f60adca328aa31c1a3e946968f9f19023e6c08c93dd07123e6401c85a501ba050c5204583857e18021c1c00d00261bec1c1814b026204ac36585828c033e7c7068f9b1de203840404383801a027403484fb07063f0c300438380d205bc4fd400d80ce001c70686390852001c0338f9b000e019c034863908520e0c0b6800d1cfa3b0c0c99096801b001c03480670c72004c214838302e22b6c565926705b61a3c94687a3266a0032565c0dd1a590e0e033801300d213ec0038f9f1de2383473e8f9b076e151c07e919f08d211bc2958fa281cb0e0c761400d80ce3d1c0098007057e344c48c800d076e050c5fe80e51cf50036033801300d2001c7c3800d1f39180682b88f90c0127eeadb809d8c7210a404e8acb029601a40b6817100ce004c00382bf036e30b40958309005a03ec15b930f28ca0e247068d2d263204646a082450ea61d244fd4adba5021a0c3524acb80d202740b68067000e28d66d48ec3032239f24fdd419016a025c6b8409d8c7210a404e43839de205f473e409d80ce004c00382bf15b63e7c7788f9b1c1a02062a3801480cf004c31c8067044a0c2c1b085ad010203a457b82a717ae013c04e8c8b04c24a341c196688103019c1ad801300d213ec355808108c61a0421f95cf03610206033836106b60c2c04081731e3211522d6c7a30b5a5a8a22ac94d1b8a3c240c28e9483c327ec51a408180d21154033835b06c20c2c112801309f60afc31c816f01de37fc551824504c259a40408683056a430c56581e087070e0c63241e18256128c296893f03c23c82565d2152b9d1aa631c8a1d153a3b747f6831b1fc107865658ced1f161d4c3b7930523f9019e009806909f61aac15f863900ce05c40b680f31a06499c16d86830d1e4a3466181b506be30b455186f309464cd4ae781e08ae703740688dcc80cf415c009806909f61aac15f863921ba340c93388f905b61a24341868f056a4a346828da702e65a3c65d86f3266a15cc67e8df3006e019c02d8e391c6610cc70a4573ac320d9c16d86ab057e2f0c00a89fb0c0e28d4606961d258615cc3544c0d8e360d625e1cc0d1afa2f0c7898c04981b33dc0a08ef6980b00e4a084433842a3d9a033ccf71809004e31c8429000e004c7cd8067002601a422b800708651806b47817280cf4c7c00980071f36004c0348457000e10cc0098069000e05c40b791f6802718e4a13801300ce0d8498f91ad02e5004e033835b06c2004c2f1cf171b9a062c7f2401380ce0d841ad830b061a340c034845708a218e400983cf268a4d3408189ad0d9a101c2f186cd192e1662203c6ab0bea180416c857c8027340c2f1806706c2101c0b9835b06160c34034845708a213ec0099359181a31bca2988d898df31bc64bc48311b131be637848511b131be29784a6981b0c34034845708a245a43658c0d29ca006c54ec421010b2a7400b40139976340c15f863915d23534153824524ba004c0429669192e30dc63788d90b2e14b264bc2bf22d2303436584c9074e31be02d8e6f1466169409f8ce719d5303637d82d90bfe1c7a042c683056e0b5c042871f0a5e24947ca4a938052186601681688bc7430c3d185ad856a) (ReplayFast.packedGroup 6 0x31be7f48eab033a374a61bc69521f530aea5f8d808d5349d4354464b82b230aa131c64b04c52666288899891e713d44794129826e04a2266c443099930ce09f8d208bab088c66243f18baa0fc24a8c21712a1308e311928a80870f2c0214c018c5e4ada5ddc50518652b6e34e8c008c3b18745dd4acb8d9a32f254ec41316c1285e7758e71030a367a190c34d064125960c4818d1ad1240e4818fe4921f060c0c68d768a2b566c2888f5c86431454190490b8d42175437848c99c6e3ef41668f5090fb40649a78fa28e47015401989bb06e61192390cb0916820d0c57f41df83be354a370c1851d4d1aa63d181ff056a020a343c32906b1181e10f80b68b6b387470982c91bf11596464947487e3077c69441f989ee2c6a05bc82103d902360468ebb1cb60654790408d83f205f40c18eac80eb0c341b64013a4ee004c03a83f102de02dc0468c2504b901d604683f1184a01d400980ef016e491431c942726be159404f8e511eaa354c54e4565816e05d203ac3f10c72509c03a4451831a06246b64075811a45342ff860300261b0c98f92a507e202dc37d807506ae0d6c0f986e7021e44ecade407590fa22b42758c230a8a1a8c26384c512ca01d2200c16f19950fc620083cb07e24d64a664401811a004c1f880b7248a18e49af931f0dc10fc600986391596004c98f8451016f004c04680b706be1c8495286730d0205c492c40b7811a491405b94ff00264c7c31c816b26be1aa205bc01301da054c04686c3229a4a941ae8639159605ac301817109d6131435186f1263e39ec05b88b30d0e3a2c11190e082331004487890a802749dc08c801307e2159431c9427011a3094922935f15b6115c303456582f60fc631c8013284e02346128119248a0d7c39190df0bea0fc422b935f235e05b42b243f1811a004c1af87210d0219cc08c925880270fc400981191bd239521f8c013011a49146b281190c72054ca7f92fd099237a49af8d0b078e394c1f8816d142e07f46f580ff1e8e16d2605ce5b1e42067c6c54607aaf22a722dacd4b1ca630dc2da85df81b603747cd45b597fa34fc74044cf9d4240640cf8dcc86eb08341038f2a858b0dd416241139816044a228c36d0dda1b821baccb52a9e39e2132c13f028a385212ecc23185607e672381891db5046604692a503f21a8c8a685ff0d861bec12e835702f6114427d81190d210976046914d03f24a9436186a30bfe1bec087860302da44ec6ff93411d2d07e6009817302f21a8c046914d24ee180c22884ef08ae18e421484c5098e491495286c30da21bec97e820f06ae06dc1af86f10bbe07e42da41c794f203320bbc3751e0502366fb931f02ee37dc0b78bdb0c7205dc0e38265079e37dc04f86fb011a5544613825d29ce45a431a86c91a361a9c272860718de0ca49a0408d838e05dc6fb809f011a4d6405e408d838e09940bb8df70c72027c5ed86fb1cd602349af86a70c2e1b2408784cf1ab909960bb8df702de071c5ed8e6b26b205dc6fb809f28a61bec31c8e691ca205ac6a887190e36390c29584e502be09946574e559bd60db2657ca9d243e39542644265813e09741324a9d995e39bc54e8d989c872f6c353810f1c8535466fb817702d63542721cd5303b23572720ce6f1e4537de6fb8639038e39a40bb935102da35d61e383f0995f3c8c54e8f168dc3398473784310c7636622b5c0d301b233ca0e3d48b038d04660868118838f35d41ab871b195e1b0c0bb86fb00261b9c1e7852b09c6137c5ed8465021e1b8422982bd0ad6071c79c4dff8652046600981189aeb32bc3768367195e1bb426386c32b9e05dc37d84e322d20f3c31c95ff002606dc1b282270bbd3546a298454995f1b0c35186f1061a1e3c720931f02ee027c6ba94530df618e46a8871b06ae0d6c7938e61021e05bc0b48c0d09ca213423282bd08a6071c68d8caf0d0e10c26a8c6c30d461bc4189830d098e1becae7871f09c6137c2ff836901de37fc0b28d511a0139066ba8df782ee14ac6d6c4df02f51e5e1a7879684cb09948574d99995e3c5a6bacd750d861a8c1ae86f09b2f03145604d7582ee1b0cae7871f0c0a17d426f84e30df61e3c35184650de20d84aff801302d609bc22986a30bfe17d4a198e429acf3bec72d82e91dd5343e09b81411d01305e0939388915722ac60b4c0b81be3d62481c63b1fd90bae17582e91f5d22b660588ad02fe3902456cd7502fa359a3a0cd671b5a0ba46cc46a9942e39ec51a863b1d5e06446eb417782ee13ec29541f99cf639fc0718e1f0402088c3bb83831fe905de0ba817726a20f1c0fc835f183e37da2b2c6a91cf507e697b817726a20f1c90f8de926b2054c67589ad0c7239a400986fb1e4e14ac2209475120617ec1e88603235e07e444a835d03fa3d1c1f889b51c524d2434981cb0aca343c6e680d511591596311807f1b2e2a7411a85530e8215920fcc31706c905de93b81f91cca05da0fcc6c30a5607e442686a3098a51d485883dd0c7211046fb871b098e004c37d835f25ee06dc1ae86f12076177c2ea822308a64d2405e8e978c7210a41f84e8b812610844b2c4f712c939fe6de8e8f03223b2a73dcdcd1da6064475048b391663b6203ac0ef00e939de11092329ceb39d475d8e5b03263c226a5cd2d1a9618ec6a14e759cea3b3c0c38e469ceb060490c4e6b80fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be635a8af89f8f343c7e34ff7841a08547a94e2d807200f47164ff3abae31544834ff18ad63cec68a4e1b887e0efc1e2849d0ce628fa3f1c43f09121f8c24f4a3b851e288a059c9ef140202cc51d4cb5996a3e4c7ad827f1b512f5e2fe91b2892b390caf49620891f12542478bd688bb128c5fa845c9bdf10fc2514af98d622be26ecc1490282386a619ce97085526c661989b0891319cc33c84a088ff122423f49b1936237bc09e8dd88be73fdc7f9900f076a3fc2276c4ed0b1a17ca7fbc3b707620ee47fb45c98b923bfa7f9c3b307763fca261c4c30982024a2e5c9df13ae140c4ea45c98b92172a7d4c017152a293418e8a5e9e7b516c88a4dff9e7a3ea25e9cdff17a540a621f962f2b0d408e1db849297af0f0c5eb501da03a56ba79ece1b059a3cf27ebc44108c13a367eb84711d19407668492c0a027503426b436f86de1cfa704d0e71c114016208842116913a26361923c94bb10a429a49539ef6538c7bb48479aca404a23dc69908f511ce309895288db11b42398e888d73174c1c48a5c8c4b155494243a180620e82178c1f506a218942aa82ab0d724014423945d0f2611cc17850158d2a1a7453e5013a2da0e92808c6130cad4016316835105564a44af94257851e08bc12b500394220c744f14fff8d02118a36cc6950db13f3e58a80749f9b05349c04a6394c6217a742c6a10ddd11be7e78fcd08de3a127fac5bf1fea1e127fec3d3220d205e40b954c864b0aac1924be38e722f8c48045ef8d061bca26cc5ef09b13fe61578a4c9feb48b452e4fdb8d3a1a6c5464fa79bf2195a289c51316b93e760e284789f2b17ec30186509f171aac9338ccd8d061bc2042c017010a3332481c9031f253e1e903821d02493ac675881951c993dae4e096189bdf30cc4d88dee9ecf00e492f89049ec3081c1088f5a9def3bdc7db4f3b8ad603446c54c298422035469f44ed878650fc10e44db89b613b230cc0ab0c312fc6614819717e107860f08f609ad73cec6e181931ad52ffe5ff8eba9def350c7cd8e311faa3b3476941e183c23bda7b0c1e11e353d7611180b6852f084414b45d181b6084444545cf8ba2173c04941bf837e3c12799cf331db53d66326864729613cce7998fa29e77065c6e14f339a9238dc7ef8ecd1f79222e128874511153b3648292f31115370e6e18ecd03223a4a789cd7128e23b72785c3c9043936ee7c78dbb04f63daa313cf0b0302189a785cecd031635e277cc6e90dc61a4277bcf210a763c5a77acf5504c200a4a754ef39d76362c0cb8f089c1f191c7074eef81de36944da4ee79fd6061c756431f863e05d2764c23b275d3b065368a7710fe2a3a73fc33d145d37de27b8a1a981b370c74981851e0d0c7e18f8c0d02f614c498f815d1ca2021c0978c0a981b05ec29880bb0e9e1cde8b58c0a863f0c7c0ba44439d1a3b240be8f0086430a7c03a431f863e1aac606431f9cfe0c8418f8531127e3b947ed902f1fb607e40ac834d20c50c86221831f127e05642988e7f0e6e3b047ed8df7205e07e41908ee69d8324fc81281f906723b9a39bca9319da0a7c60686790d4e3b0487081e9012249ba18fc31f0a6239fc9c984291aa63f7c80c8655943a0ce4ad7431f82b214c473f84410caa4e4c18f86a708c10c7e89d8d532a4a1cdc18f80169aa7265c5c2852116c11cde30185fb1cca517c9c19194863f3b9439b8ee5063e354a32ad13b0c0617eca92829f089e58b432a4eed863a2b5a39bc737165d0c7e1a6831e9dcf13dc5404ee59dca0cf48d14ee594be0cec4eb431f8d5e0c7a303c2610c0d383e326829f1c1d3b86340845c9dbb0a7c30a884b04de529c11c81e8981b30342304ed7811210aa760c61519da195632a845e9d6b11042164dff953a37fa754c9ff067a2992690c3551a41016602c8a56886705242194ea781e23942751ca2d26b53a5e1e283bf06f93a2e14f836c9cff14c42224e6f8d2a4b7a735c6af271e1b6a734c6970db5395662c845e8cab4ec49c1865486430ab41904bd3953a2ef229ac53517a511162228e549ccb1a8c91b430f86220c3a730c6790d021bba72bc5d90ddd395678f901f0a7a4092274c4410a6213a25e3cfe70a863c2229acbc71e36150478b44458a6a1112707c0f1136914e688893da888b3c842a19020888749c40ba868f088a110c0bd9669013e383a29ac5350a723c6a729cd89033a3962721c5fb0c06195a6a7cd4f2bad387635790d89c272ecc593831d15c52b9e5de8b2b063a2b9a6ffc41116dd37e63188d232ab137de27b8b94820717fc2fb81030ca13746b3290589b0b18cca9f4d819d3a3abc2c08e709aef402481485811f0127ee5498ced020e27ea39bca950e6e28ba6a9d3d916090c7e388887120ca1cbcb0288cf063e275a6a8c3cf0796195239bc695055a08c439b4d4b9ada09ec7384d29879652da691c3cf0796196265bc003076a0ea465b42a19ba205fc76b429b85360a840494add8a0a143c5a947439642459456e430f861e024a11bc867046e1d0a690c349167d268663f89a09a17013c6c24bf7897612fca31453797ee14dc78b8539203114de29b85451e41259672b89651d4e06146e84cc5a1f21c1a65ec1991b052a762108a9c996b348c13c827d1b3d32be6578cb50326065c6b64cb59af606747234caf9b8a3a540c88ece9817302c228c4512d05) (ReplayFast.packedGroup 6 0x19ec2f7453986823b1a26dcd8d1f0d13460ac8d6a88a7136c89b43fb89ea14e21f9d60d11cd0e461e58e1a86070bcc7e3429581623cea080c13b0201010e260804284e31abc57c41bf84b606fa136c4f721ea44fc32e83d50cce413426841eb878e114a0c5c6b51c75044635e87e4820719e42bc40ad815a33c2080c2070605031e3518ad0808712244f5400b841a002a01ec0db1115000e5ed800300ee01f421580430ffa01540298557007a001c2ba89a0807b01f402181030ffa015402985591461000e0638003007a04041b0827082032a64063c6090bee00f413780c703d617fc2fb865307f5031e34686090bee00f4137855d0aae1dccb3480430ab2176c00180c70cfe1a2c33b908102da0444136403d82e2000e080818b153209c454c8003007a31346098ce117d225f409f83b514a64c6c8e282bf048a4cb45e88cb918e509c65e78a528203062c0b7810104e203bc5ec93152aa2009c1518bf72a8e22aa138ca990aae157498183fa8203062c14f86770d16031c66c81008317031c2ff868b0bee19dc0c582710ca60fec0f58cd91b1d09c602185570ab219f42ed426d8c1217dc13685ff0cfe1c7466e8c551eca172a0c5c5ff0bee195c080c0431a9e3374664853f1899031e14a83f3018e05c41b08bcf04e204042ad40c7818e0a545e790dd07e604044968101179e315486e8391196e2bf402185ff02de2d7c98f890727ce200caa840c78cfe0a542ff835b0e3e0fcc4418101072232dc57e80c7223605ca063c5ff0202155c2ae930302de0fec9f380c7262a38ac0c58c4c87e70a543c68a99179e43741f94b5f993a312c6468c5b182230e44be8c03041a3d9a54cc04324562f623c6c29506b6329433f85ff0e3e0d543c643fb99c2010c001837f0d1a155c2ac8bc92cd20fec65543f3808617fc2fb83f2925b320c2ad488381ee0f2c631468582aa006233ed1e522c50a565ec80430cfe17fc345868d0d0a17dc33b888302da05c414a867d16be34a432b48c782823d9a14ac6090bee05c413780430aae15642ed8c5703d71a342ab855d052a07aa441c36d110617dc2ff865317b24fe465b8be1118e31146c780bb02de3674a108c4118c230ea463c5f70c1209ac2ad816f263e413a441cbd90086155c2ac83cf28b20db2401c02711565104095418ba11e000c01e897d0e56062c48c8c0728aa30ba0c5cbf10302062c5f743f38ca23fca14acc4524cd010e5ed829517b2010c27886090d1a155c0b68171222a200c1f992670aea320c62a88c7115e220c460c2af06861a6c45ac33b12590fce14a817107e62f645f683610bee010c03d86090aae157413781e70ab50fce5ec86090d1a0a540b6911507e6010c401817100060dfc45a9267179e320c62a888306762f72021c295118219fc33b8b6502a6010c54c829516ca054c46080f50cfe19dc3788c511b392d968bb8a99852a230407a8a990796222254cc29502a2230407a888522a923065ed829517b219fc33b83f311b61bc445ac36105290fce14a817107e617fc2fb86570aba05c4304826f0aae1a3493381eb18aa05b480e8ef687e718242fb826f0dda31142ad4295852a155c2ae83f30d1a22d404193030c122e5c9d791c4916b0a5498d83f31532315445a88c1052a19fc33b83f30de204042088cc895332f6426382950cfe19dc1f986f117b20f3c4df8b969343000c1bf85570ab22f244d04a5384e2156a1f9c30d07e528c663f89b28bbb00fc1ad845487e70a545ec83f301ee20b22adc0030aae32846708be9146231721f9c29526362f6437685f70bfe194465c8ce119920fec68483f287f7328460982cf18b90fce001837f0aae156454c8a9f18ce294a14ac3fb17b219fc33b86f1052a0f2c2fb85ff0ca618249ab83f2852b2f6c1fd867f0cee1bc42fb8609052a0fce1378c4518ad0a565ec84bd17b219fc33b83fb0de2000c1bf8ca9188215642ad83f317c20a5484a8c6102de30ea14ac55907f63c9c2ff85f70cae1824346855704d659a40b7911509f60a5461f8b65170e2f042ee8b9a852b2ebc5c08b951dca0a545ae43fb87f62f62601c13f028a300a62bc6090bee09b4001837f0aae422261fc0032362317261dcc4d182630fc61d4afd95fa315a84ec30d1dc9426e03e80770855426624b8130988b000c1bf85f70aba08849564c4192fa31140718c40a11f508ca154dc184463702845c223010542265e48f65050d19f62ff85f70cf942062ff85f72102194a3fec07d00f61ff2840d1e50cad41163199044a0ff110492c8fd6a0f704ac66550799fca151c7f34b318c8a2cc283bc13b028a396a834c34f06922ac2808c6332021419e1a7809aa0c7184c9b493830cb14186355868327013d8615286050bfa26fc2e78651078a572a33ec4870cf93d064dd84609dfb1bf48524ef39ec23d02763cef3031606046bd4e4d81e60a9a6a8cd7104d235f487781e8815302a4308467d9aa219f2551cec71dfa2a8c7264bff97fe3b52175cf7505d63a5282acfdd1fb215047ea4cc3811e330a77ec187030238f2763cefd1d0605f4763504f912a22aa822c65926ce195a821d26f0792117a81fc4bf02ad40ee108820b1e6140ce29594b50a5d40c66f48deaa05b18cc2974fff8ce63ffa815c43f28922ba425048538d5e4ed436e45618ac22eba004c7c30012214a807c20900d9)) (q (ReplayFast.packedGroup 6 0x18d464b41c58b0a02841ad81178d861bd2050c35b06ae0d7c050829f022e08b412581c50d9218cc2cc9245184a56b424b87e884971b249228c250df65864b398031005200b412595ad1a0a332c24b949b07be28c2125c02d248a0a7c099852b0ab6137c64241c58d9218cc37d955f0b32092c2e2839d12f628c208bc0a1053e0d6c1ab835f04c60714131857f2126028414f835b06ae0d7c0fa86291dd63d8c17a84ed045e045c3bd90e70efa1b5c7be9277142e39c48d686be89db27d44e7812707e639c2271c4ab0d2a5912131c55501420a7c319858506ae1bec14483412b5a3094131857f21260a7c1ad835f03ea3d8c8fe8d9f142e0bd4062890714b2184c01a426394022c34591822f180107165008b1903ea18a411781170ef6463449882a90556499c53340a186ae028411681c504c50a167758f810306063475f8b871b3d098e1448285184a098c2879144850b2cac40b801684c72c3440b8b0a838b0d5c050822d21260d7c1ad871b04c628b45df8c27050a207461284e31e320712271c55b1c825acc50b8ced0b020ba41cf8e9c850b0d5c1af80a12126098c5df822d02621e52131c35f06ae0d6c2c283410142424c38d842904c63094142439583ea3afa142c22d072a1d3c0e24263845a1bec40e8c25072a30941168289112a125c13185db0c2e241c0e24263971a07144838617143a0a1480d86d71f6d07160fa91fc81430d7c1ab835b248a309405095892abe58640168c9909da0efc9ad40a186be0d5c1ad856d0c6a491461280a1145a2efca5e81c504c65864b39802d0256332c0018a9284c71b2431a92450b32426467581772d66285c6b38d991dca0ba42a38ea4838b539c3648635248a15a413181c50b32426444341c58d92491437d9619038a00b4348812b1996138c54940a1844e0d7c1ab8c25053a028430b86492aca269c891802d025613b650e8d9881430d7c1ab835b0ada1b2431a9245184a1bec3fe88af09da0f0ca7388ad11be24b405090b106ee20741ef48dfa48a221ca468c98910f05dcb598a171b320ba473182c9110d22b61e186fb04b6222c2b790b111ce125c50e88ac919b120c00948af8c6a491489182390df61844016802900620d5c1af88af09ba0f7a457d5bd09ca05d23fec3cd26b515b616d82192abe1b2431a85990786539c11381e30ada22743648635248a1bec35581730ffa5a9c473421984322f2240bc8172add0a1659984d7161a031414248a78e9e05d2450c52b2489221e70c8a648fd3332c15182a5053e1bec549861922463dacaaf8a310b8a269c81f90b08f2b30941ca46bf82fa3afa2c2c35706be0144027805317061614116839511bd16161ad835706be0d043f4858506720cec45788871d16001c47e4585970601f4144858506720cec11a86bf136e235c4538e8b09ae309c3ca849b13511afe450829f0d7d2286029804f00a20e5445046bf80ee014c027805100f601f41538c270d7e0e5446646bf846a014c24d8007136626940fa859f126e3ba40bf91808b0b0cec361823512761afc0fa8629022e1dec87385850b36049249dcb83234a2284745800713651fa6028835f009e05da37acd8d240e26fa2f4c93b120112c62f4833d067227da12ac7032a16095208bc36706da0d048e640098da2384436386a3022e2f3c3c0800902874804abd41178da2384437e86fb0d8e11a4351959b19a212c43f489190012303c37a8143022e48024a3cd930d4215ec4a3957b05b239da5f0c78102652f7620587d52a350bf607182fd20451e1615486910dfe29d47fc8a5e8b7f1a8436385bf0f0a120c3774bdb853e55041b692951db92f661a990c5253d2f46288834d067232b4467885f20dd2eee27a8bba815349340544bcf8d8e1a8c21f8690896b08d435e81f509692f263d18e0294a30d8422a429b8536185411d951904de088c5284bc18d2a48125cbc17f1ba92e1e8d6836c8e6f1cdc0464b65952605ca5afcfeb1e12062474a4b31847647040b795c295fb184c2e786508c4f3b240b7862695f3588c43344499b460efca558f6f08912b4635a96129533400c4f94a63824e3602237cac903ea2daa236c46f08da3a322a7c1071e3248042a74a5386b6414a001c0031df9190e00186429463000c59840a9800602a24fdc00320c111fe001847e93d7000c7e649b580062f8a4d0c0031ddd25fe0018ef892fb000c7ac49438006383a496c0031b49241e00189fa9203000c9c0425f8006097a203c003080d239e0018f388b17000c2c548ab800626d2448c0031121222e001961c90df000c4bf484d800659ba401c00325851ff600194c28fcb000ca58478d80062402050c0030141043e001810e85b3000c16c478780064b723c0c00326fd1dce00193408e3b000c43746dd8006213223ec00308f9184600186108d23000c34846db818a08d44a1439583ea285a1b8c37107291a361a795708d170824249467f8bfa1814328466f86a64f92088c66f022119f636d87870db919e653192928cef1d3c22a466785561e5a313d5f5053e08ec79e836c8c13147413645ff8a3a45022fbc41316ad17be826885a8af3292c0fa8a848abb1e0444f455b984a332a2acceb10306062471e45578aae15640cd818f034635ba2acc5570c4e3ae40cb8d888aaf155c2ac8cbd1d6515660c1818d1ae5155e3138f068a7f) (q (ReplayFast.packedGroup 6 0x6dc0b88d2d01ba026405a8f6707da09141ba8f968dab052c0858ec30256009c7d1819928e636a235fc10b1d8610c60a5812b004e3e4c0db8430862f1aac11090a30d420c5a218c197019236a2085c14b1e3101b610a806c81cb05ac69640a5835a1b54072843129b23e6c0528fa10e6a0fbc69640a5835a1b5407280a502de34b2052ce0d035a1b5421880e51cfa53647cd80a50db61afc99c89190eca06cc2a38f9f08ae042a39ac6d5035a4c7c2184483876e0eac1d88f9f1f323e5c241922c8e37041c9008b868dab1b540d68717a4020db236ac1071d8605fc6d48e0d01f6009c36a8f9f0192021c0758f9b0a8e0edc0988469233d1b5644a86d48db7033c06446d5829e3e8c0c18f191d851afe09f8e0c8c9322ac30994ec86eb19245418f0b06e9192610382151fee4fdc7c145738ae630642b98be48adb0b2c1038c048ab72dd4719453d9a92345429e8d448a6f0aec0ae91c089db08bc1478c22829b05344264477879e5944049446f9d3e3ed41748f7887bf04ac81542559b3e0ba46b640b38d2a22d2050c0b3014216141ad835f068200d43618ce90d46363490386f5026223c46858b1500260a2412a852b0c9630ac19d83de84ab0a242ad815907be0cec12a43df941e08d4aae883486470bbc36a847684ef049c568413589f656d201ac135006a0f7cada8013272609da12ad59704aa149c7ef4277826a00d4050835b06be13ec31c827706460ce46128429203a366213bd5b508de156c0ac8b8704ed11beada8449826604c401380870192095209ac03506be04d419183df89f600d2191d5b5114d04d61af8135184a302a09ac135006a02cc050835706be149c612832302ee0ce453d950f14dd0c8e27e829f199605640bb83390676274436d89d2826b0d7c61286ab0df604d438d86350e2e302c1f98263205104d61af835b0b0a00d4612881d07e604d414f82a518162e9c26f8cca826b207409a8a2d177e13249c9413591f2086437d952111ba222c16d4035816602841ad835f068204d41918339067600d419c833b046a0a2461283df000e188c45c8a8914d622dc34a80c5228636cc6c587790e6a051417b872f10861c04ab486410a8a038201ac35b06ae1bec319829f006a27521efc23505122d4c5438a2122861de4832883505b605641308172864702cc050835706be30941a08f031b7a05dc0bf92791d961fc4083886b111e56f212acf032a5e09da09ac1350142056c05982af06ae1bec1a082550c66005c34a9223053e0d6c7728035a4ce1a0c01a42779d961d3c0bb4255826a02840ad80b3055e0a241a0823518be1ea43f890c7104e21ac8a182550c46439431f81ef0b36557c237869510f109561a080a1046a0a2405982af02b6317c3d490c722862d72090c50509ea04820e2c00713b904d6050850509ea02cc090c23510c6198428284f511c2412a059c0a10b0a0d6c1448341016604840e28277053e095427a8505026a27bc470885f2239095656f89e7046a1a5419d95b90e060954525885f0396420c04182a92bb509de04d82772b72001c525427789ea141409a88e104ee217c82889ee84ef56e4470885f0e02493c34a8af1197e29520e2c0b301420a2413b829f15ae27a419d81c484ef02841a0809b2a0e09da131c78111f507161918ac082431b0c05980a106b60d7c1a08121038a026c295882a838b1b0c009826282430d6c674411782fe3b2a059c0a106b60d7c1a08117248a02cc36194f50136309413180132b62153c60540b3822e028405981212b5a0f7c04d4121984a2b345608d97101502ce08b924506be3094059812103c2071436595ad24c611220e2c35f07e6302a090c0b3022e0d6c09080130136326c4154121984a045c1af81c48167309408b80a106b60d5c1af8341016604840e2d5b12872302a090d359105a13ec29b40b3984a4914144844503c213c4404948b01360a7cad68121055a1a7419c88b52b6602ca090c12114a9045e050835b06ae0d7c1a087190a4e309408b809b0026098c1ef84ed1a9a56e4090ca49038a0482276cc250a4e0d7c1f985270026332c26f8a5c87bf56e413bc0071499098e144929b0de61bdc349859b1012098c56096531499098e29a84f10c4643ea08bc7190b0a0d6c37a8116838b03145234117853e3094050811713d2365c19d8dbc822f0284612829f06be149c08b8ac9157a278c255833b1fb249dc0bb4117814213f41448341046a18bc06291430efe1f5c6ed4035854a0a7c1af86ab006a184c40188ab02e502862c2835b06ae0d7c1a080a1038a098c08b8ab884c7071414f89e1045e2ac4144869509f21c0443390c722862aaa0e2cab105122adc31181c51572098c27c8c371f76166c2d086d7045a407c92288cd2b11098e34a8623051213c43808867104e4f7a0e2cab70c460a2436181c509e2098c674801284c71bcc37b869304ed071655881c5155e56d400984ed0ded071627a8175170e22f4674874e81430d6c1ab80a1038a098c1ef8c250ada15a667485688adb27fc532958d161515a6361856887bf02842c2835b0d860f7a2b4c013156913b6404853487bf049455a83cf1b1a2c52131c0a10d8616141ad835f0d564a6c37883cf04c636347e7426381420d6c36186ab0de24a6c0e2859b06ae0d049338035055233d41168ce90026305c58b424ba48a) (ReplayFast.packedGroup 6 0x1ab47714331866216043bcc04f0eb7031400745818e160d044a492f110e21cbc4a486950eb61c02198c34100aa014c0278b6d0ef204648048f8120320cc44a0858110ea21c46bb88110e5e173449e924f0d360fac2b147798e16234c2984331a29e0cc44a0475b89e2213a39ac34d2d191cae27d884e8e53489c38346db8c4251a236ac50120e91afe9a9926b0daa117a2efd5971fbd17762de955e8b831b2472541e5867607922b9c86b271915ae3558c650d2100260048a26896f149431580c517b9122627c907110ce217c43487d520721ccc92a44838a0a2382233cd6526aa1bba04ac33b139900d600b803509ae122454484fb0852205201ac01709122a2401a8aa925a621d43ea8466806b1bf42418a67012a18cc40e8a5514fa049c1a28a71015203146e28d6d006a04c4a2086568913005c2418a6702422952241c8d7090633545444483802e120c554835722d2499452a8aa103fe2ca2241d0ed122d119e5d08a7088bb127c244843f2c62486a20dc14501be21221efcefb1d8a060c7de43758116023c04883de86e341e478442f79e1239247674295887e1172131c263091a49da104c4bd00250796394870283a708dc9c641bbaa824f9c1e695e9036e2f6a0c9c865271904e627e92a9127d039635184c51c52117c7308c7b295902be3398ee0801f36f40078d8b015e05ac0728db300a20d7465740af99e6003c6c580e51b66014c6cf80511ada355c0c98d95027206ec2ba81d3015d06ee012807d03760e2a0e9c0db03a506ee6ab80511ada0afc486875300a6367c0c98d9501ca36cc09b800f1b1601546e4805b0ae2375c10483af1066074a09cc0511ada014c6cf8cf30326003c6c580e51b6604e415f81bb04a2074e1b08098827301446b680531b3e064c6ca81390ae906ee02a8dc91b8e0ea40288d6d026e33cc072890d0e9a1d4c3ab87c10e921ef43f7857328c2373c23884b706e22034430419384a6334a09ccdc700a235b409b80fd00aa3724082c55f014b1edc08a400f80a6367c00780a51b2a15d40828cf30ad6355c0578dc7027208241028dd701320fb44048dcc827301546e48dc7075201449b78d6c815f014c6cf85711bae08240574105801e02946ca857500f6008c0f280531b3e098404c820501be355c0288d6d00aa37240578c911b8d02be02a8dc900a235b42b88f0f1bad02960298d9f00a235b40528cf304a6334c6ab40a59aae014c6cf80511ada01e403b807b00fa02ba007c0531b3e01446b6807900ee01ec03e8d57001e15ac06f8099014a3654057ccd3048a3392052c01f1ea9003e15f80511ada355c48687530f7a1d2448c8039027206b40728db300aa37240298d9f004a016c8078dd7015e365416b81050e564cf46e380a500a6367c102809901ca36cc02a8dc9004601ec0f39303048a33cc2b9800f29d21bb46e7410580aa372403c807b17f60ea41d68dc71b9e15c499b8772815f0afc0288d6d1aae24343a9876f007204e402a8dc900a6367c03c807b00b6080c0dd89cb03a602bc8a48cf30abe37341d494cb1b8d0406486932308cd039602980511ada0954080810501ca355a082c1051aad04066ab8101020b0b2c6de410180a235b402a8dc908e2373c23480531b3e01e403e810503261e7c08086d10991064e02a8dc91b9a0eac029805104aa21ec6b68d9f040e04ec02d914911da106c471410580a601446b680551b9211c46e784691b3e01e4a3386d102021e6c48c890d1aad03963ad8128801f080400782051b6602641e680f70bb9003e1d6820700b60a546c5813f006e1cac3dd917f22921d4ca679179180a365400782bf044602d412285d503da371c052c55f10c102660528ef10132039451a8105263e34b2082ce0d014a3bc404c80e51cfa3b0c0c98f9306ba3e340828f910596372c3a98375036a0bdc9bc4375814a3bc404c80e5146a39f476181931f260d747c681951f460ba47ad90d30f463e6c2ef8f2f09064d1a17bce0d014a3bc404c80e5146a39f476181931f260d747c68f911b961d4c3a480e7009e08047798981042a018c0498fa5048a50c42e08f5c81cb0294778816b1a5a1afc7d080e507de3e6a072c0a51de20394a308f9e81cb0294778816b1a5a026473e8e0d026e1afc7d0837501ca3e641d68471233e4c9408a85410e9a1d4c7cd875929b24d0c6d4819d17ce425c17b8f8c86eb02941ba8ef081cb039435fc0a50fbd03960528ef101ca3e840528ef107de3e6c218c0f5077e10aa202c2cb2912372a1d0c3c328fe16341d04375813239f407e8e0c8133052c78c80991f1a3b0c1ae84308133383476180ff01323e6c1798375074e0f2c1e68f9f23d64c9423492fe86eb3b0c1ba874d0f8202647cd80f50296014404986bf1f2e1b6ca2784690916121c7cc8fa306f61014a5b8da88db71afc7cb814b00a202647cd80f501263b0c1798e0d01fe3e7c1d9812b25fe009c234932523d6088c10e8f2f1eb6226412280bd0eed1afe35f814b00a202647cd80f5012608041798e0d1f22456c1c1812b23d600bc2e7838a8dab12743538bf48d7f052c02880991f3603d4049944f091a3204a7e877286eb38344828f9081331afc70681ad104a3e347c8810b1d86241497f86d5090e3e7c3ab87ef092e3e641d68469028212cc2a08fa1009a01440a5812b005e009c71187530e92)))) (q (q (ReplayFast.packedGroup 6 0x11247e884970836525c01780fb1c424ca47ea83ed1f92234c08b91788893051c7d68fd902920eb401b804d089245243a984931d964cac7104449828e3eb406f814b0422085408b8f911fc211242138fd4828f037c1ae8fc5028e36f424981971d95162e1b08f908927042c06f444987da3f220a3c0df28e6009c90040df81be112208bcfad041a162a06fcf030b0211a424384971fb23f440a3804d075a388401c85df022e34e406f936b0925162e2c58f4281bf3f641d6804d1e06051c8f087271e063f648f08fad1c42051c04c80df042220cca6c875326563b2a393cfad1c4200e47ec88091fc256cc10a92ee822f121c7ec84971fa23c0c2c087270a864c7c7ee8dbd02de045a393cfd9075a3c0c0a384690fd5177e2ef92031d95177eb438fc28b03036406996851a71106e1db88b707274ca47ea40df9b7a3c0c7d6809902fe05dc2ef8ecb01be09ec7b640df820e50f47ec8f030132025c05880370422037c78c8c991fa20e4c20d874723c202d4122877724c658e4393406d9f5a1dbc69c803701ea026406d821100da45247f083a9075a3f247ec81530b023c2c1118f6d1e861ddc8ea93048b173eb46518207042208547b68f910b163f82469c04d245a3f42466d4b71b7922ee7ee88b982da3b2a45bc3ad07663f441b98fc8916b087ca41430f82aa0c3c26448af891a1e1a20dc04d075a106a0c4c21f03111afe21f86be8b1b03c403d41c386e6162499f947f0b1a070c4b486108f2f535c018933c8ee325f4214466d882a2caa335cdc30a4314840cc81951ac514866b9819f1c7d1436351889119d112861a7835515d50e7e21f84a1094e12ec1cf4375a786041c1ba839e859b0d5c3ef40218a1a13e4010865d245104463cb81270a420e3c0884011809208341668ce7121a1dc43a980111891197e1a483d70a36056cb08866b0cbe1994336955a915b108454a48a78482058489647c386fe1f0a451c4472b92003a44cd67d1635223eade810f02e9223634a966691171a7434a80351113001c26b4887a4ee04cc098895708c2117c017808f24d9206e2cd85c3103608b237ac30d06da4a0434186f4910b12a4b22448f8d4614ac21f84bd05be33a4451889109461a942474883952e00d243dc10f02e5218e114803e90c34f9c1e6954090bb373497e812d23da31aa427c59b238d212634c86af2bd91c76075871c90870a942ec456b8aa63f4a007c00f0ad511de007847681cb003c07246f5801e1bd2412c00f19a9205e0078afc8537003c14d42c7801e0b1a405c00f11051ff60078f608fdb003c69547e9801e3d022e4c00f0b91130e00784c28fbf003c4da45cf801e173a229c00f08a51f760078e56861f003c187431f801e0c7a2b2c00f0ac91f6e0078d3a8f7b003c6ae4675801e19d23ddc00f12d51ede0078c7a8207003c0814167801e059a3d4c00f129d1e7e00789a28f2b003c46d4781801e22122ecc00f0bb10cce00783328eff003c9f0477b801e27f23bcc00f197d1d6e007885c8e57003c658444f801e113a2c0c00f298d15d6007944684e7003c139455b801e310a239c00f0fd9109e0078c34884b003c5fc43ff801e2eda1cac00f2215099e0078bb083cb003c58a4189801e298208cc00f138d024e00789be80fb003c4dd4033801e00ca03dc00f012501e6007888880ab003c494405180a23a92029c55b1be5014672d85471d41013e0ce8e44808b06246c140258c661842011ce711eee11c47be4021a0ba1c3200fc4f72511003e84d804500f2003c00f884f082a24844c689c511e613ec4b8401f80aa008400f8023004a013c08c8944801f01e40278051109e003c605911b1995003e03c884f009e003c029805102da05c46578e7b06ba0d7c7798e1f0132343c062804f001e035c0298939084a09ec5208d2480f30114029804f17061de403c894100f6238c00781f5033e3e0203cc0791706014c010801f009e2504007807b0322238c093892f1a0a0e5203dc8e317062504029805103ea39c203cc07d06ae01e45c1804f00f6261c4a080c5083236fa03dc35700f601e40298af480fb0d5c03d80791706014c57a89b280f70d5c47e8079009e238c06282671b7d01e6027834f0eb6238a03bc419203501161ff8045069e238a022c1e507fe0114a5a88f700f201f44978949127213242558fe6808b0ffc4a581e51c4a15d415f81e51fca01547f183ab009e003c06b80531eea014474a83ff0c7201e403b804500f601f401c819f026e24347f587530fba403c8a48191084e3fb410282031d9e13e448b80991fd223d4737864509be160423989668aeb07947f283ff0aea4ee471280551fc6014474a83ab009e003c06b819f1fd618e439587db0322109c76784f9122e3fa426f896d1a6e22ea395c0511d2a1d4499c45758aea3d140298f75040601547f1804f001e014474a8e250756035c5fe43ff83ca01540278051001e0ffc0ce968b1d390ffe7f283ff1fc518962a990d68b0b13e44604503845e18920f2c1e500aa013c27e81191272142c49793b712961cac28189328663028432b41e586621dfc3bd834103ca1e04027800f0b0a09ec04c41e58c6611cc361893d0d36581caa088e31212223415781e48f03013c007805500a63ddc1ff8f7a8ef70cc43bd877f8ef2252a3bdc07b00fa2e0c05090448b0325d487a914f0e22) (ReplayFast.packedGroup 6 0x794005835f24ca4bd4b56810502ba058492b94f100661a0c347860311fe573c1cb84a281f745a4849813706720d247d781691eea04ac10380fb26f2389209bc28915622914311817715721a8c09b41778d3a45a411686b10b42553487d93bb107613d4160846b155e563c556414981da0a7c0c140598252351c7a782531399002e02c835f0016495c824867b0d1e06d40b68e2903c9002e02c81a906be499400680ed06c253ac0bb8149139a54dc0b5800a82ef06a400680ed02ee06220d4c36120ad0626076835514ad05de19e835513e105267d782c91e89016602c80ed06c20d7c0bb81488307001c04d4177857e003410c899b02d33ebc74a8f750276081c17f879b1232372c712414b984a32ba0a4c0ed001a01641b0835f0512052204ac0951489052651e83551f5e3a547128303059603f46e58a4d148a4de43aa8511046a081c3d08e1d0601051e355836106be49949258739056617e40418e4d0ffa3c12031c3890b9e572a02cc05906c230b202cc0590216003408280ed06c20d7c8d0835500173b3c7d78e25001603fc165937927ee081c7ba4059828e042c006810501da0d841af8289053e30b427c824500c6052402c8d210692227c43388270db62c3a0a3c00d020a03b41b0814682930d54031cfaf1fd23b3c0b88e251a7a241416595bf0ea61d240314147956230b419c8a4c825338d41658fba820b0d7c079400b9c4a3ebc7a2800b1d9d03b61b0835f069e03b493280f321720baa079c10b020903b61a7836106be3ebc026834f02520d841af80ed028e0b2c52f82cb01e629a48b4909315ea08b2079c2cb035a1aeca80851110ee1d7c0798f7505d206a40628a5881e70a240f787a3217243647a2802d037208bc93093851d2a4c8c6e540ed82520b2c0a0834f01e60d7c0a4814b01da1e8c85c8f45005a06e410692611d2a372c3a987550ede1e849c28307048a0c748d040ed859605047ba80ed040e042c9308ecf004e241406487551b8a1e84183831d02a30314539414ba2d2424c7ba80ed03ea4bfc547958f024215e20a4c34f06c20d7c0a3c219185a03b209bc6c311e21e54378412986be0d3c712411786aa0d3c57f40ed81da3a5208ac67b1835041619782bb24c103b61748f7481bf1b048bd40dd825604c4225810910dd02962d4861f0d5e493c74888f5186e2f04433886510be0ecc1058827101e40e49cd8e690e1e038c1648351137101b62bd8c8b050d015e1e7821c809b015c026800d80ae0034747806d1b7a03440c880ed1a7101b698f8057194634e406e80db01bd015e039809d00da41548f080571b7a00347478191117101b602b800d02ee01b42188fd080db015c0398fd9001a3a3c71080fd026e01241d6917900da03d40828fc900e63f640068e8f08e20eb471080fd026e4c9405285b12bd23f82082c3c50402045c0a8807a80af0274039800d1d1e4bf4781805723c1027604e80731fb200347478e2101fa04dc651919f022a0edc1d983bb075a22dc3a68fd51f923f847e8933f0eb2162409481c31eda0ba47d6871d0fda05da04ec0731fb200347478e2101fa04dc024846908e23f4408a8753020a50bc04e4105801a3a3c71080fd026e04543ab87ef00e63f642388fd108d201c425c81051e06051c7d695b3040e0e847b641478402051c7f082130b15051e0a8800d1d1e1fb41e18fd5198215d46de8d3903220fbc45d4105835a0034747817702fa47b47654073820a3f540a48073029200340a34149801a3a3c765814902fa3c0a0a4cecb001a3a3c0c892fd1b79043e0878168828f47b40bb41058796051c765800d020a3a3a0a3d46129b201b2082c191119903b60b58eca80af536402b409da45a3f22036c00d02ed015e0be8eca809b1604781400d801a3c0c02b8fdf2b2e060c38d8eca801b00340268fd500ae04140368ecb00e705ac0b68d3907de3f72036cfd91c4211a47ea83b71fbe14eca1d404d80ae03d40828391085500360a58ca3020a122c2468fd100e60f2c07a8c6d0402498407d81090ee638847e48e2d013a3eb40a0800d06be045404c83a9009a1d4c8a4806d01aa5a12006cfc5001a0d9204ec10b1d96015c7ef835d029100367e882250f2a340c006818927ea3eb47f08f6d23aa0b9c04e407380ae3f7c082848b1fa23f541fe83ab021601342468469194623ec0848e210072051c1af809901c61dcc7e4837b0f8a0d747d680ed028201ca0a3c1471fbd05260cd8fc4828f3f140cd8eca820b052c0978e171d96015c7ef802728e606646de4057912a015a076cfad040e08441068f6d1f2222d47a14057994603b402b8d3901a2037406d8dbd01bf3f543b88f9080af03b406f80571fa1037e06f814b263e525c6de802f01ae0e4a02bc1051f92037c0a38fad092603b40b88ecb1c4203fc7ec8fdd00ae3e440a4814b014a0fac2af8fd50c0e109c7a195b30b49041606f81471f5a124c07681711d96388407f8fd900ae3e44a6a87570fde033c0a58ca3020a3f5482a80d729a236f47f083c91bcd04164a1960080af388402b806b185236f45ef947281db3f641f68d3909263b2c71080ff028e3eb40a480ed1fa201341d691790422083408b8f911e863f24082860681db124c76580ff01be03b40a38fad0292052c98f841b00b645e41008215134e3f821f6c1471f5a3f640a480df0296)) (q (ReplayFast.packedGroup 6 0xd740b5904882731a3c15d82b904221cac33d80850d064f1c368931f0de211e413982230a2a36ec175809904f604e2175cf291c0a16947af413982723552108c171010904e62c18db0810b08ec13493c11ae2570c1ce80850272084417282eb0652054c213816d036e44542e486831b820492194d3c104d20eac1fe841b28b60d8c194817288371bfc0d8869087fb1bac1b642eb85d605ea1d5c6e506d90bae11d82692782109c09c815304220b94ae18d7105d606dc4e142eb9ae209a49e0821105ca04e40a98085037a06dc2e4823b2b86367429b812b035a0e74175911502b2145443e809b08de2f4c5e29037097a40145c041bd82ca1d6a09cc23b278209a4218945b083608ec9e082690862516c88a83ab010a0e74ae18d712406516c5138139063e0b940de93fd03620ff209cc1650dfe1a8c5138139063e06c4231897f17ea3bfc43e8d77147110c61b68085047614fc88a94ad02da10b2213d45b08370d7482943fd8d8a1e321d5c23b2b8610a2108d0350109075e10882071ead02160eb808482632a2c57082f51755021611d80850d0609a49e082e5222a04c41ce836d02164fb4026809907fa059428a8e3707563ab21fecf6304f636ca1f6ce371d5a3ef41d5cccf1f01075e0989056810b08ecae193c104d235c4098905705ca2cdc2ed81d70a6e0214930804d1d5e02647df8f83199e38e2042c53704d24f046b8823b2b8604c482b82e5166e075c0d6839d07561a74930804d010a02641f6863b09f241c4094886902da1ccc8e0875b1e66154434793c5127d0fb604d8c53257e28e20ebc36d02630e7411d93c104d2516c829911524060d74098817b03621e34b0f8736826309a49e08d710476570c1ce94a728b6414c88a83ed06ba480c367813117ea127c22b817a82630e7413493c11ae235f411d95c3294e516c88a83ed0d9e1a0433986ff0a6e05847ff8deb08fe075c09843ed8f462cdc1f686cd1ffe055496d859526b22ba21f6d33517ea16521cecd7106ae0e721d5c88320250e86085817a873b568c92b4393a35a22f21c8ccc30019009637d8024812712fc25d809287130e245a984ff16910e26283850116ed057e411833e8007057c0b2967700050df6367878c86f7424442f910117750d86756944b20410d7e80c90d31ba90c063618e8483771664a3e859282ef0f14057413186fa00ca06fc0df01aa349a06fcda101b633ba036c06d0f7601b447b835d005e1964a3086f680db06ec03683012b5a037c0bb8131168a2d6c1258ac08263037c0bb81bb00da0c04ad686330ef60d84098835e86c3037c0dd806d0ef60d845b1858515890d8603680df02ee0c04ad6877b0c520d841258585168d0d9627c928886c301b411880df0ef600bc56183e500ea291a1afca0513c6092c506417780da260c017807506da05dc19c89d081bf01b44c1802f01be154c026836d02ee08ac84e41bb860256b4319802f0b8655f48e78659077e0e74215803110b104c619081ba81bf01b418095ad11ee0d043bd802f0262037c143861523920d7c27c881304570f4c11a8ba10c5e08aa1afcae316fa092c5d640df826201b418095ad11ee0d043bd823106be2b8c5be95e5024e037c6498bac86bf01b409888f7068213e4409835187a62e8431791610fa104c6036877b005e0db40bb833b050d01b64c183012b5a1b0c41584fd11ee0d04319877b005e01b45598b2716262c1c27c81271742031440d87d30fa21f6432c960b27521f24397876121a65104143907d0e1206ac09882511abd01b64c183012b5a23dc1a0877b005e154c1b0807506da05dc9e693e3012a427427c83510cb2103c1af83d3174218bc3e887c922c252bc4fa837f0d4613ec093806c86bf344c52c4351812a170c1a8822d103e0d7c3eb82ab174227421b0c983060256b436188f7068200bc3c186a30dba17a415482e7239e08b41af86591c02434c1b08a5f15622c443338b0486c313e427d8db886bf166c50583512712207c09387d716222e8458043518b36170c59e4177862a18cc017817686031b0c41589830f06123a0bbcd852c1605dc0788780805f00bc05088f685ff0d6400640fb81fa331a017c2a5054603ec0178843020a1bda175c67b199903b60b282ea818f0d04006402f811e03b400582a5054603ec08280c70dee055c2e6838b005e04ca175c5310eb50b9e33d8f9c85831bf445142978c6a1702072c08b01c909561ad8a5084970d3c25a4177861a05da031c6a700c5087634c8c8884171a5c3c441eb8d96092a0e1c63327cd06a634489fa801b00341b2418981b60a5a0c1c45903d505de14f8f1282d309546d9414982ba0d62082c4c5098e01ea07dc2a500f2175c07d867f1f2a0c541ad810524ca414c896867b0d061a3c08687dd11fe051e0b08032820b0a9403c84c501da002c07d829f063e13ec29481e1213a013207dc2a500f2175c18a82a30f520f147ff878e81db0a9467480790bae0b7a02cc1650a5d00361b3800b801606d40a380fb001a03b402c84f9020a0d840058c2d06be3094637410586c2002c616835f02da052a02ccab1067627a2005c0fb00160034076836106be04dc04a926525ea5ab4a75816b02da041427a8058812b025419e833913c104de4f4833d14990416525833d13cd03ee0da800b001a03b41b0835f053e026c0a480fb036a) (q (ReplayFast.packedGroup 6 0x278c21189e7000e2734adc96ad13c1108e211910513c225bc4e6446b87a612da22cd13d0fee112e281822c8893142c2828b7887ff26646a942c1829e240215bc3ff09f20b0428882b720490086208862b00410ffe44b80168583225c41284f905821a4c34d869d1fae00d4254844916e22d045e5850f08221de4394833b14850b0644b907110be420c1ff8b0d05822dc21ffd07110ce1f2c27c964706fe221422f42b7912e005c27c84fd056e41c4433885f10d21f5481c873324aa234456442b7912e005c27c84fd104a1bf4349865d0d361a747eb83ff006a12a415b82b50aca2c240b187110f7a21dcb138b668583149ca50873d05820d040ac8035067247ba224c52705810ffe23e8fd68613156c91c816509ba0ffa07ad61f01ea458a16cc06d0c6655040e1886106fa3a2c18482250176212c0f182d90d92178216cc6ab0df620ac224852b10f61e7c22682d886fb06d4b28837c8893185435586330df656b4af49295100603d40b94431879e003405096510ce9109e03689ee884713d420dc15b0a0a120c42f87010cc2198c96484d287c711548f68e7484af08bc8eb83e304ad104e31a81ba88171efc6e84407895a45e21fed02520320fac7fd42fd901e1e2ca7d954904390bee305939121ee4efc17d82fc8787421c96343a1874205e21d5c3ab1dce3c821d5c1a1031e396a1ced28d0362117a1bec3cd01ea01ea160c6cb2a4a0b021afc8cf0f262b421a5c62308450cae51087791735013e268866b009e35e2188c79b060d0bde130821f12862272172c1550dda26b212fc16d1bd909669308716847f0d1413b4233818a2c2a0edc1db25d5088e517801713d20c744fc4043808601e20f8cf371e9a1b5c7a941db954a005a0b3c49509dd055e571815702ce2b640f88acf00ee56b4577416782ce2acc0ad81db15e62b8c27a8577050e01dc577964d1586103c58f885a82cf088c0b38af2844707c4567807704462bba0f8cae303e2055e0ab8af283e301dc577806d15e22b8c2718ac283cf0cec026407795c601dc56184190a1e03141af407795c6059c57984fd00ee12a4009852715b22b0c1eb86210832031420587d5100a13d42a4407782ce2bcc03b83571566079c94d81f083cf2bc40f38ac283e356e452741e782ce2bcc03b8ae3083203140f38ad90a4e2b3c42e84ab21a6373a0f3c16715e60d5c32f8ab280ef2b8c0b38af30c7245a457681e715e2176c2d08ac3018a01dc8698dd683cf2b8c0b38af32536293c34e95b91586433455996ad15b1076e8898ac282cf2b8c0abc4f902ae1a745278ac3222218ac2088ad9004212a49c9415789122b0a03ec019046601f40df8bd704b20c2c0ab407d856600640df865903e208cc37a807d056600645eb91150cb2390c4d786152a7e53bc6b890fd0c62520404f85e1261e0f0c3ed407d803208cc11f82b3037e19640f886ab00fa059c382831f2cd217540ed4167803208cc37a81bf0cb21aac2f083c902ce079a0edc1b108c501f611982b3003206fc5eb91150cb2184c2e7865723da03e404f92672cd2076c2b8807d1ffe101a11fc019037e2f5c1ab8738846706fc69186f5056600645eb91150cb21aac37f92672cd207c40aa920300f64d6423e847f28924f74a4091ed242e307a0f3d21b063d06fe15986ab24ce59a4529830b0ffa06fa0b3c1b12519006600c81e702ce03b2112c30b061201ea00cc2b30032492c39c9265001a17e49f785fd06161e0403d83c5255a59a200cd0d303ce059c29983f300320974110c35d20ad00660f3816704420064159905706ba0c7c0b796690b5a3b240d8928d06fa48b42ea859082cf079c15983572c0e08cc9f5928f001a17e49f786810c1e0c2c03d8e9702ce14aa0f3c1e704471b2cb0341e783ce0acc88a822301ea03ac1128f19047e14bc605423f8566079c917422385660d2c11282b303ce445478c801900f60efc02c849e83cf089415986ab047608fc12f82230ffa079cb34425f856618142fe822504be0b9417b80f506ba01ec8458d3485ef08ec12f832b048253140b942e5879a194a12fc225251e3c6411f824104ce00640b2815d006614bc24f83732519096615991152406415a112c30b20ad0886110831120ad088618682210032176437b422181ea1bd200cc2b325020f2c159926702aa59a4110807b01ea006435586ff099211f44578c0a8447089468f40658bb21962030c53905ed017e01c803b1bfa38b4032857100be00dc67e8ef500c2316432c406580be00e401d8dfd1c5a0b94703879700c22fd471c859104b238ba030c039006e33f47168989266638c4209893480bf0e7401b803919fa38b402f806100ca088c0b88df3036601d43b3801708ae461c27d8e3312be22342594223873a1aac01c803b1bfa00dc67e8e2d182a38d427b895f000e3f5c4c48c590cb2390c2b882230baa097c05d81051bf10e7601c803b1bfa00dc67e8e2d01de098485d839d1c6a394427b947712bd0e760038989006e00e467e803b1bfa09844498e2d18b205bc2ea804d0cfe0cec94b8910865315046a2419b8a4206840d1819b1ab10bae9328d5084e7545466142119b6a3cd41678faa827304e4042823b02d605c489991148273021409c823b0a6e05ac05c817126f64454347867b1c521c8c49293508273021411d813902d6445209cc0850272) (ReplayFast.packedGroup 6 0x26432c8ca71fca3fb4481826301c60ee4109809b1d2a01240058099023e14844cf8d3c8a4305ac98f8cae8437002c1ae81b70a42086c294d2fd196914862618dea8a3708a40db83dc88733584733827b1ce508865d092f920f9006600c807d00162f5c1108738838b10e4aec81c48a3313ec75a45138d46045434845078a4e56c4922854e8a0716f42ee87a329810a4e118829287570eac5af44ef91664bf445444ed89f237da26ac4f709f22a021c2c5d3070a211225bcbf50df1126e27a910d0e5e44c436a448982de2ffa224cdcf0a8e37321fac207228d0ed68d0831d01290cde1118ab1132a2baa16ecee500990b56587969b16090a864b2920305423adc6c381991e390a8648782a0859b13c418f4293868e255486a429189521a9211bc2370e11095e638907083bb233c43883390bd6457c83641db984a4c7c13441c5839a1efc3c592d920b220fc16a8215076a34fa02ac055022f13e400b405580aa001c01a889f10ce1f5442f9039038a440408b8357002e41240ac8ba116aa06be1ea9156822f015408b8007006a227c43387d510be40e40e288690e66440441387cb0c460a44149801703b62a941fa84211756272431e854d0a9242141dd81ae838b454c00b834106ae24545d08b7080ab01540ee8a3b002e07148828a1083bb01544128a012b72071202ac28f0132309431c824500aa045c04c81dd009a0d6c0058bbf04ae332c60e8283867a00d212bc639048a015408b809903ba0d640058bbf1e32016460541dd8016003431c899101d2587c65388d908aa1aac448413d8c460a3c835869d10ce48d4332825680ab015409e8337040504f602a828f002e04f44408202827b2b24311841909f2331202ac1dd05060b7425b82cd00aa00d4564906b10ce431c09e868d16d50b761418b0c859b077416e82cd00690b76311828f20d60cf44338c9f04ad0a0e14780170db620e43978282859b12dc39295910a550a0e8358203800e00d20eec0a1051e026209ec8270c6a0a3c276834f002e1b6c56440c181822c640f380c116320774adc8034818303044128b788183005c56a834f0182245c5c840c1818212dc16640c1802e40542448b9106ae030450c904922a605645bc844920e2432c26a40c189122e4425b9607006a2b5426b801306ae256c4ac87ad20d6219c41390c723ae0cf4117834f0c460a3c41e950d05ba267414195711f823a0c3208203018204f42dc4489802e4054244437d896e581a0eec889002e077450c8ad509f20df45c4869b00320a7c19382d9172112262448b4a83bb286414f861529de195c6c2865903ba078c3188df929020e721bec29f0936078c1be91630616110a26ec00b0131103611682331616103458b431782d635c2170c673062e0b82175d24b294e0baa269cf1f12363fa2268d0851812438a264d1c1222a05e412080bc80c319dc03044b980c24bfc65744b78d961a0c1ab832f02ca14ac95344b586d24fb465a44b3abbe424cb1044a39ee210547b941df836a06dc03185cf03be01ea24bc0bb275d12560179470822307d4314811086434d440058d2285af1254026849705ae289419d833d09462c945458ba90dfe4a3c94b85fd0c0a0a3c04c835b177e1f9447c907a85af125c24a84f105ae547c9bd853715161a74190836d04b2332c98f94a71aa10c86278870110ce209c144829f175244d45ab42d7809a2c9419c8a8b05ae001c5d442d7809a2c9419c8a8b0c2a0a7c1908e8b17560bcc185869515c2110c38086b50ef2072c16b8865173e20342f3884f1749125e026849509e205bc24b8ba90946289476493af10960a7c5928d3503960ce42cd8a8b11ea078c5cf44a386760cf4592807d1515125e0b7804d12ee25e42788b99092e219c4328869104e203c399800715160ce419e8421164a2894570862306964f7c31e8289042602149e084fd0a5a2e7c2a6854908d254442d581af835e4bba24ac4f100162e6402684951752125c434873302e206b4278800715160ce419e8421164a28942a684fd0109125e44f80071515125600581b5036e05c40d684f1092a103c24b8b9f0c26173c329902d16ae14548699144892f2e6492788690e6614542a64495813201345eb86592b86166c2e78a251d0e2e7a249c519225a0cbc302824105762b2a247cadd172a146c5ae41919db63ab40c88dd487130e245ca85131701123627a8576891714c498844839c8e067c6bd445381e20f2c03c4443a1c209a4a7793712c160f342c6407180e20b2c1c184ad002901160cf8044866318cc19843dd879e055403d43358ab2110a08cc1190a32114c19a83db07ba11fe15d8032889b1bf42268bc288fb56dc2ab4427a63e30946b844239db240940cc8dd281a3025c06887450169084610885b487f70f5c949886710be264c5e6436fa4160b1a010c9e90042108c4f180210f8e109a010c3fb13ce13ec4f8847d13c20dbc4f283fb13ce278c5e889cd088e49c4254802088fb11f4438872f06de27941fd89e7088e447483889ef0d3a1b1c3c689cc88fb4b4c4f843fb93e2444c4f1436f93e20dbc4f383fb13c50dbe27c846906dd11be2378423884627b2237c42713ca138c4f1436f93c627941b789f1084627b4271842686df13ec4f289e30a0e1c2c315873f0a6221d43ea888706de1b846ed442393c6108c3e389ee8847))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc6478c99092212647d98691201e15bc7df40e7a83202d4762809700ef46b46d94061843e369a011c60f0c0a17f44d0401ba2d223dc36181530036008c0098b8b15a6049459440238d86008c0a992a52b9e047c1f192fd0972137c75a403194ee0cf450a40238016054c61280608037039c018916912c22ca4018801b071e039c361812d02a61a94523804d067a0ce42378aab22a6573a00dc0e722d225840118031025a054c03b801b04fe3f8a00dc0e70d8645a44b08023006204b40a9871f0c0a1beca71943727fe26149aa8467196a251c37b801b0cf6002c529859d06e22b0c1a18b0680ef10640eb859b0b3a0c0403b81f512a5008e07386c322d22584018815311ee1bec0c48187071e2b1c0fa86a300462ad20c4c6c322d2054c10941879eee07d404d4125abbe49d409240e782a61b0c00686eb0df60b0401e83e28063054c01880e705ca0032073c15300621b0c8b488f700262da4254812d254a13f464a8a9f0d3a48a2045c4491b1500c601881530d8645a437d808b01ce02644b08cb525fa0dac374818713d609e40c441878dd2008e4f589610045039e361812d02a61bec404800b06e2003437489eb241e061c028408b8dee1b0c3779169025a054c38f88f7062a0c4c4b081e5013232d4045807b01ce03ac1b882791efa3dec2a38eea8117022c06541e58d5619ec30291690016294c026822d03ca022c5168a5d052207ec064802905c1079600581e526b602541a18370852301340058a2d03f60b84016812f04a907ee21481fb06e100c609681530d861c7c30288f722d2538ca1b83a507464d542338031011e1bdc33d93fd196a28b40058a5306e214d402682e1045a07ee18d8488825b054c3619169042645a40fd812d05223f8a096c15322d223dc0fd8bb500262d6c06282911fce3714238812d1d290a461a78ae484ff3ddc13c827f013230946e441fb82a61b0c8b481fb04274d5414841fb82a61b0c10984f103f63ad4ae741fb83f6054c36188f722d2004c5ae838f1fc6402c37382e5079e363418195df1eed07ee0a986c30e3e23dc8b4859b05f20e3c1488fe305c6049400986fb0d86166c14885f50dd605543c783031eee07ec4a887730afa3d242b08fee860709e413f80991a163722171c59b0d8647d2148c78f0745084e0a986c30e3e186c30288f722d20a447f482130b360be41c79007286e0e946b28dd300621bdc13f93fd1efd084e8139355200e0e3c109429182a61b0c38f861b0c0a4a9427e88f722d20b8c35184670522084e5ae82131032439c397883b249e227c31f899d16b229b414493a114110a4621486bd071e21548008819103e1cbc3f387010cc21a7423a829120390b8e47b81530d864a9427e859b05f20e3c18180130dde1a4c8a882e2860723dc361815305f2166c95291f5071e45a46b28fe3069219b217cc59b16ba004c2ce830116b1084e3be8ac083af382442a4189a3ba3f8a0a9c15307c64bf4657816d112d054e37d850d2549047e9e685ba814f029c0644101a3da11f206dc651078a5a92039cefb1e3610cc791406980160eaa02bc50915222a541368a80807b00f4024c049001900f601e84c500d2015c01e86c3036e084c080804902a601ec0f9890b0a561a8c36e844d09f64ec4610405780ae00f403492ff0d8606dc005804925fa136c6dd83ed03ad015e01e806900da004c02b84fd26220e22034c03d0da2015c005809900e601a42988583262224fc71b406980ae0124181403d80ae002c024831102e213ec01e852d127e3cca01ed351078e0c440b88cf9007a0c84005805702a6519c4d680db09ae0f041d38de90092047c97f809b00d20be404c8073031212d2188c03d0016015c0a99467135a036c9a883c1078e0c846f480491842499c188921f023e4bfc04d8c5314f6298c54f4311a6a20f1c0a9946700ae14c4988893f07f900f66f4935100ae012401e811f060714c4988893f1f79047e90f81fc81b7004c07184fb01b500f60a989ad28ce002c08f803d002635fc27d80e2807b047c005804902a626b47a380571f7605c403980991a6600f4762411fa6a20f1c0a9946700923edc1f58fb081b7004c27480e280af054c0b5816d023e1b4402b8e1702d606dc00580491de6026403984b501b609441818de31d02343c165932d06210c0e04c80731de60c0c7b1827b22d636ca181c303080a381c13d916b1aad12d66928cfd1a0e333c69943619bc60e0c740421b93ea0ce44e94057836e054c02b810100920d6428d803128de56240fe81f31bd104060db800b0092054c1ab92ff042e12d402b851b26f605ac10d8101009212d40db815300ae146c9bd816d02d6047e9a894671ae9040628d81b909521b44082820102023e2470583831f1d04063d18a37023e0d8471b81011ea1146e86181ff1bd21b1409244b586ae085c97f800b0092086c0eb83ed00e5086e1ab853083af3e247058e791f1e3d5c0eb82cb1861085e27e81bd127d084e024815308ee3e2a08fc04d0132232410b83ec8093518402440e38a5a24fc43e404981c6047c9a883c700e6084c28d800b0cb20d7481886ab000e0124690928f0fbe05b460f411f8626047a109c35d22d2002c109411f836e0412071c21b0d56002c28d835d00e6038c08f9169042749d4294411f93360122071c77f251e49d425a40498016) (ReplayFast.packedGroup 6 0x371c1d98c04804701dc0058d8b028a016c00a8001043e0134122829d04c23fc467987a31b3e081c0118dc91e4a373c6ab82cb00e2339a011c07700021e8c6cf820704c233cc0058ff1053e09146c58145009a355c165932d0f36016c6738307075e0ea43688dd7266a371a00ac023002a0614005800100ee01341ad8c250f46285c0b4820700c10056005801500460004130824500ee013468a8c251fe2362c04b80b50e8e1d446e58df28047002c03b8e5b000200541308d0701b209146128d6d012e02d43a587b5009a02841ac83191e7e378a00acc2500ee00ec02e8e71040e012c0058e5b002a341c06c803720ee008c8ce806b297a3a8cb4f8eaf0c720f2c1df8ea51b021b5c48e406b9cb6366402882b10a8a3a6c22b8eaa804702841ac800b00760054683800106b601bc011806b1d423a94a5e83bb1d5d01be0058c0b01ee0a946cc83ef083e1054755406b804620b4750405d8f46000201dc0010f4601dc01d82070016285c03b803b040e08547c18c750002087c07482a729b619143f2403b801601dc000821f009a00ec5df8a2d15ee0174030c0fb17d5017617487a3142d00ee005807700020a9401d82e90f46032c50b403b801601dc02680fb17d60a94065402387720ec47208e9b0ae23d7200ac015000201dc1ad8061263e008c01d87a302d201748cc82f680bb034c0c2805b001641dc7388ea1040e01742a284011d55017675093b90abe18e40d986010ece3a6c3dc85711d5e0ee42db87751b0100ee98f800100c2005403b804d004600ec0b7809f298a002c63493b9212a0e4c5f58d99142e151416583f48077002c66540239e0a00a47aa4015801600041ad8e5b002a00040308077009a0d6c0058df30c0e03f46638215040e3c8c77585bd212900566888d66800301dc02680a106b6002c08f80151dbe0b24106808100d601bc0008d151be6008c0418e5b01fa4de46b390b900525542011c00b002a0d6c0508077023e0204035806f00023454077805d009a3b7c164803b189e3c6c03983b7075a3c5c78894450046190c850408380ee002c00a835b0142047c040806b00de000468a80ef074e313c0a7807b024a089c78b83b91e45000676f820d009a0b2412980010f360c1c096831905b60ed2040c35b05b601dc005801506b60204096831901cd0206040804d0016005476f82531a2a313c08f931f1b16035c0928f16810302841ac800b002a3b7c02682531a2a01dc164820d01420a2498f805b1b1602042ad8151009a3b7c1648249041a094c68a80811e3e13dc0518a4a810305bc75d88c71be5005608f8077009a02841a08145010200ec164820d02fa020c0458159235a039c0b283190292016c12980151e5a37743688187026213d46028cfd02de38d20c3c077009a0204164811f02fa020c04580e70632051410691ad00b60d04050815902ca052400a8f2d0a2230142978e368293277c4e6833f13aa1aec3d7931728d900560738081009a022c03b82c9010605f4106811f01420d040b281490da2061c35a801502622a5434a84ad09ea14143808bc110d20ee485e41878d2a295c52591470d5e2fca0a4c0a1029246b403b8145009a0d6c0058035060e00bc3cd8bbf123204ac5f58dcb06c100560458165030e1a5435a86ff010201341298077059205f40a2811f01420d04005851d17e639bc4038015036613c44388cfd1c6e1d8c0ba910d263e1f040ac814907b22fac092874f193238c42348e5f28f638ba0c3c04d0102092403b82c901060a24051cbd914d5020e1ad80830566039a045c00b02e6022c08f95508117002c0b980a301de022a051c00b01420d640b98027030e332c37f817d00ee013404082c9023e002c09288fb1bca2ffc00a408b80ee0204005817d01420d640b980a30482445433d8027030e016c37f811f1996049409588fb011e2efc518949529da17cc796817f0115061e00595b682fb30940058ff1023e31a40698bfb024b250c516935680031dac8bf82c904a6000405a4081984a36540be800b024a0204795804b00ee05140268dfd030e50e47a680710ad9061e6ca817f1d79020608f90b9005a039c9bd91ad1b2a02045df812b02f9020685c80e726f646b46ca800b024a00b41ad821900ee0134017808107d200d2040c1851cc623ec6fe8f4d03e20b2c32780811e95054e6a08034824b034c092931f1b29047e03b804d06b6002c1228299053e039c18c81db00b604b40a9814501a6047c6fe82cb1e7e1ec43a8811a82fb0614731411f809a00ec164820d067e1ec43ce876d23360c1c08f81d5260a0e9c36885af0372157c2f296191f05054e0268d9505920cfc3d8876d023e4c140dc96191b3d04b60268edf05920cfc3d8876d023e4c140dc96191dd5049676f80d91a39047e164820d039d039e050835880ef0d6c0738d3300163bec08f8077263e36cc0bf8ec528a60d6c7dc800b1df6039c699804d235a027c6d9816f01a63eec2a18e15002a0b3c7aa8f3681cf0d6c647800b1df60284073811f00ee225454d8fb90a863eec3b88db302fe446c76240779df63ef41ef818d00ed039e1ad800b01ce047e7408efb2d6605f48d68ec481cf0d6c026800b1df6036413281b30eca45fc07382531e6e087c1228769006e028405b835920ae1e8ca7592331ec600a401684a51b66047c0c68fbc823f)) (q (ReplayFast.packedGroup 6 0x4d8c34a9265000a438c0398b8a80df0d5c932806f00ee01cc5da407786ae016c26b806f24ca01cc03b406fa4ca448c249839b00dd01de3e38b6880e7026c1a7857f03ea07fc251406980e201a459f8bbd00d24aac034869d111640d45534071800a132c247406f82ba051a034c09b21560016034807300ee2cac0378b810136001426b834500e2049c5ae84fb08821a548c2835f14562a443bc86ab24e22ebc71484a912460de414b8bb480ef13e4038842900de026c27d88872d22401480b406980e601c400284d700de026c5738069024e13e427d88871d5501ce412807180de2ddc00284d7172a138c5a94069800a135c037809b162e0c745c7400580e200140344071810201dc186806f00e256e453d407180e2026c0348077061a1b0c36e8a79019a0b9c040801b00de4f34000812708720ce4548807314dd020603b830d00e2026c03486c300de2c5c58586a30dba044422682e7082608b203bc071013601a436186fd00de01dc5a486a30dba07cc55a80c517c20b9c0b48431038d01de038801b0002026404d80690d861bf403781270d461b740f98ab517c20b9c21881c71a9501ce037809b00e2006c1a0850b024e08d415780690d861bf4062875d02b21a8c27d8be109f213ba038c06900e2138459f809b11a221dc3af806f162e049c690848b02b208cc0d54071813601a4037848b02b220d404d806f00d234840388b8f177a122c3a781590a16049c36082af0da21e9c3d587f1231a1d7c43587a505de06ac0d28207017e4e341c08359146501c604d82af1a4201a4037848b02b20ffc596914a80d32e5403890730da201bc5bb850b00e2416c0348ba90a5a026ca808873231a01cc81a8b2080e7026c1a9806f16ee049c36082af03ba19a41778a87040e0e0c1f98de080d31b0c02d8b21067201a454340718d4601bc5bb809b10be40e4a808ba90df61b0c5f0852b04e901be038806f00e62ea41ab801b172a135c3e38b5280e701bc04d8073150e1a7419384f9172901ce0378071087e1e3435686cb0d8e2ea426b8b3910e21cbc88e8b9480e301bc0388b2106760ce4543832b0aa62e541158b5280e301bc5ca905b10be420c3a1406f904a026c223806f097a13ec216406f826a135c573842900de0c746438b0a80df48945b7406b8a4e1b2c1cf943906e900fe36386a1001a1bcc4858001007d010e00d835700021b0c28395b5088e149cad8843b248a129c8f68bd504be05bc1b6842901f2010a034c30d192a10c494d4061869a077202ec05d06d9016e1ab801a80973aa419c833b13b500fe2608674807710dc1e1403782b2122a017c43723e5007601d82a3054a000400e803f0019007600e800102950076152916b000200bca5a801d053e012c01b803905b900de0058001054a0a8c14f801d005e024ca5a803700ba0184025805b2406117202dc16f09f632ec297805b24ca05740b08033072e00fc3f1405b9dca0272025c00b005e024c01b8001296a016c01c804a80c3193c3268647077e5a92025c037000200bca5a8093003a0a7c005804b09f640cc02dc1e1077e016a02ec001001900de000802f296a00da025c04d23420d545e384d2807320942974037806e14bc26f8038806f00bc049843f003a0a8c000849f093a041ca70800c805f0004151802f003a00dc6f5800c806f007414f82a3054a0004005803909f6012c37d88cb0c660df401b800d0ce61a0401f84630c9205cc8d68ced15260e2ca7594950c9e01744a6837080bb3b94834843c80b70004005810105460a94006803f04a9012e01d803909f60a8c1528001001614b41b3803f00d100ee00e802f00020e4201cc29f054a002c5d340378c6609cc006401d854a00040068225003a202c1e2803a803b0a7c000800d06160a941128063006e024c005804b003a13ec01c404b835204bc0169318807300042958068806f002c2d68001053e0a940068225003a13c4185806305e606fc017939300760dfc3db83bd007216441b891e103c213f401b8721113609c434a833b0e0208b442f8629188e40e43868b34806f002c000829f054a003411293930616018c0df88cb0d0600da01dcfff11960e7201cc02f0002003400b800b0b5a13c418582a5044a018c17981bf053e1edc1de859100720aa434188cb0446276419b8e1311de1a6c11689bd177100e6000800d001606fc18582a5044a018c14f8037acd24c64a6f8b648047415c1ac40158506054a002c55b02ca10543ad4001984a000400a8d1100ee0134050835b0016016c011803b000a0d6401c82632872096c980400580160004050835b000a0d6482b803726f63c340b940378096002c050835902ca145479040058016013403b80011a22016c011835b028a034c0bf818d000a017401b820723fa012c142405d9daa4084025c0a100b20d62002c04b000a38ca025c077000234441038e06800b008c0c6817f01a601dc0a280150142379471b81070e9e32642348e2f075a012c0d98769018a0012025c543223638d201dcc4f18ea0514069817f031a081c61e8cdf28a6335c01b8c148073053c47d8c1d007100de16580711809008e03b8001002a34446cf82070016362c0a2802317f6087c02680a106b600ec1ac80b71aae415c16594eb006e00b447d8dce80773fc417b8c68807300b4a7540378072016c2198dd70ae2) (q (ReplayFast.packedGroup 6 0x302c8f6808c81fb005c03980fd16462c340eb90cc81fb03f427a813081fb13e407e870710be420c8b28ade8263056c11380fd8672080a06cc4f50936140420c95f881af036406b807a81eb02fc0ed940303b902ae6d58f851a5e3cc481d80aa815f411c5d04045808a04c2001c0f5003a000c38c86c90d961b0c34184fb089e44ec307812f02c2081c0e494812882519c05740f580061b2c361867309f641fc002c01d06d1000e00286fb08821a9c348800309f6110419982b528ea1334239406b879a03d421540038df6052422080050d4e1a4405180bf000651dc09c806b2c1a007402d809b2bd6332a035c4fb000a149c39e9525042601aa055c24f01a1001627d800501fa02ac0ee8c5902f502ae055800509f62e9c0b4c06d2c3e017207ec01d029213ec22f852708821194351800526b220b46f481a5016a2e9a002c0fd09f6052429380bf007a117c220816928ee17ec1ed9043000905a60a485271c2e05ac9f684e502ca02ac1ae84fb007a117c22081b7036a05a40cdcc33270505a600e845f03ba025c5418f0b072a08040268ee5012a066c0b48211082227420cdc7411a1a03144e84169803a0ca404c877701a205a20c7c6a31785063621580968273309409c40ab88820ccca3b8441017e207437d83330156184405a821481571bec22086ab0d220ad4055878d0486054e00e81f082871abc35a8aba827f024c380413ba1a607ca09cc58702c101160c780451ac60634727404f8336013a041c0550576050c095874f24ca3c5445382bb00e600cc0418377013e43bc09d41318456303202ac0550237001c00c405580e60152040c09320e1015602a8825023614bc37f823b03f6032c0a980b9003a04e409881bf02de19ec3418081022a09741b98e9917c104c635f831e8237209411d805503f6007429b88fb0a5e04e439b407789e2156c8174055904a024c08d807300ee015409f813103de40bc38041ef80e62b8415586b510ce21943ea918d101e53ecab5859b174a0d3c311827705da2dec0f7859716ae17dc1c683d3081104fe09f8159023601dc039902f113e217c8808e2700de566a09fd049000201cc29b82590a5e04e4046405580e620945d5887910be440409f815900aa412209fc06f002d01de049861f00ee04fc1a09153209205641a98adf0a3a13dc893413f80aa454c8248159022e579c2ff8ade80ab000402a809880ef0d5409f858f0d5e000404988710e5e1c04278855b223a21e4439880f231a21d4413811b013201dc02f896305560bd40c5827729f60d2c2d9867c827f024c2c788710e5e1c04278855b223a046ca84853724ca229c3de9456823700d40398319048a013419f87b10f661d443a48235104a046c26a905110ce217c3e591012072163c54588ad152a0f5400083f700de31dc04c411ba2a6412426a8fe902da3c24712813f023508d6039823386aa0d3c52b422b9162394a114c6ab04c507a65978aeb230a28ba0cfc24d04a228dc4c5819f19fd052e04b814b1d4d068e6b882691a3607a20c7c045031e068c6ad42278a0a0dec383421f803a077c1b1421988824e4c9889477091612141994215a72613ec0e3803d070d071e18686ab000e499c0e38683001a33a403840db899613d42979024808718e4021400581b60012109c5030009015e31c805680330064002420da96a001200ec01d0009081e259800483ff110c00241df83be00120fdc497000907ce198800483e30b64002407d80fa001207ac0f50009079631c8654804b0094002416782ce0012032c06500090776b26800480db01b4002406380c600120edc8610009070e0e1800483af18e444541d5902e00120e7c29b0009071e37a8004837f2cc400241b98c4e00120d9d063000906be321800480b7016c00241aba05a00120d4d033000906967d380048343526c00241898e5a00120c3c495000906162e7800482fb4f9c00241619c8600120aecec90009054e9d7800482a33b74002414f8fba00120a5d60b000905264158004828f348c00241458c722efa09dc639118904beb10800480830104002412d87320012092d6a90009047e72e80048223574c0024107aa820012080d4f5000903f6465800481f7109400240f9a76e001207bc305000903be8e4800481d320bc00240e78f060012072c5cd000903662e3800481af171400240d38b86001205fc633000902de3188004816b185400240a38c260012050c5d70009027e31c8636813b195c002409b8ca6001204bc6590009024e34a869d0069023e1a7802081171a8c0b68897007a1fa2041c2bb057220dc74c4081857211fa03bc4f715ad01ce1ab92f7001a499490191ed1382095465a407186ba00f4379404583420112037c4f3035d01a604780e480c7023c031405b803a4042025c22907b9004609d8010800b0134025833900b62a4400284f50836012a02dc0050096056c265809b00b61de40348baf091e49a2034c04b0242001202dc04b01360cec00281211455012e00284f700e201a402d86fb00de01dc58b807300362f3c25e8001248a482c2df8ce925360b1ca2d8281009501ce0398b2a80ef01bc36490670136001403b90f109ad01de09384d080df0014116862900de11a4206406f81362c5c595806f00e7135c3e38b0a80df1b2c25e8ab504661fca02dc35700de016c26b80050996) (ReplayFast.packedGroup 6 0x14ac09a413995be00842468ab8826b11a4009806d00ba4bfc03981490d061a049338463002a2fd4236410fa1a6004c001810f06ba04ce0d48188821f004c23493cd000614ac605402d8026000c234867300590366009800308d200b4054c013003a02fc04d809d079a01b43648ed70bc101be054806f002602fc001801d00e603642cd81c30136028c07ec157163a0a1c34a8364815301bc25586b308d2004c001801d00e6142c05480fd0386025c20780710b3e287c116833b021d0466009801d26b237a40a3830f0ce9043e27c872881fb166c06cc6b3095601c2054c01300062282038c4f9178101be27f90f08087004c00e805b28b2025a01cc01302a500b629581488027004c0264029985647b419a4013800e004a00dcdad0585004e00984fb0026006c2938073291600e480b84f910ba0314014401b8026006c301913a8037004c09a8013003617ec227802d291600e437d81330152133a00dc4eb0902139a009c0730026006c014cb05067229b200dc029008601bc07e801b0d8601cc37d852b229a04fc21380b90d4617a4038810f04b901be34a8013005201cc037833911322c42037c69514ee59f45404013884201bc01481390a56004c0218073027e03f4a45911d09f21874806886710be12ac88081190c6a1b2406c83e7160104fe00d914d000235c209cc50b0a0a143c5a1406f89f200a400980730162188c09c87cb0f9a219c4209071027e18f43498e888053010c03986fb0d9601bc01480b101724c7c21084f92916188c09c87cb0f9a219c4209071027e18f4349859b0de2043c0a68e7a827313e42108ffd2cb62c0cadc8a6a805301bc2108028823308b4b1f833915090366b1f8339150a0f9c53540298086522c0148001001630942f140298df609a46be80990f463dec13d8dcd019a032c92680290112068a037c0430d9601cc37d806f0036000406c8269041210fc16f818f267a144a06cc04300de02ec1b7406f80de0ce45368a8102b6024c19c84d50bdd01be03980fd0d2a2c6c41487d100e62c140f2927a808701cc772811900e60364258804300dd036608c86cb00e604e400a812b219a036424d8693095220e4b2786ee827301cc34a90cd025734c44e8411980e60464037c06f0029046603980ed012a049c00d80010d8604ac00986fb01321a8c2b485e900e21bbc179811904ea014472d96552a66150c66588bd09be09ec54984791ce104ae0398ee4823301cc07680132c1e0252037c07300de03b408c8ee480df01cc09a84b11dca01cc34a887910d21ccc42f910110ce431c27b84210a0a01bc866963f0a9a06040bf920d13e5046688e88690e6613e4210850b2c6503b610d833d0676296a071d27701c604a40aa80ed007a0eac000811881c704a40aa80ed019200f400986a3098a1b94376831324ee302c3428d0b01c504660648013135a519c07140ed8192004c29940c9807a0324172805c8193004c07682ff002603243519277098a131c076803d0dca0d644cd81191a16115208cc313007a115434289028193004c2458163007a0174a259359007a0b940aa946701920462094c03d00b904667208d9904aa0672085cb4f17262b5c1e9862f0c49040608081b1063d002602a852f0011040e11789f881ff10dc3608831210903ce3bc8214807f1b1c350803f0dde174c03c40d58ab6015411d9239016a07ec341805d0372215c03c407580ea0152063c15100b9029e53f86ee811f027404b80a32765022e1e284628107366c6b482e91b5d01fe7768b9880d3571c5974059a29e08b41a6873525e22daa01cc0030072001c6844039800601ccadc807e8047004402e802324060232011cf2102e63b6c98f8b9680230114000835d0072008c04c804d00b2042c9f6816b033e01a46ea8fbd1a923ab471b8f5101aa0042034c05902ca01cc28a4059808a01340008099004600e4027805506ba01cc3ad8059263e01a41268f511d7a06646ca406980720114026802306ba0c640348edb1f7a38dc464814101fe057a034c03900e61d6c28a4059800202640bc84171e660164aca4023807206f4022835d00e600e4000802302da05c428a8f3280b3144428282d680470114000809906ba01cc01187a30072013c02a81b7009a01640bc84c9263e0aec93083ed1a9606542414059821605ac1f684b504a2172c2768128807301cc01c404f809e01640db804506ba01cc954803d00d214fc053406987fe4bfc0c84059808a0d7467480730a61013e022835d02da06dc67480690d4600f40818460808b0114047804f114e4994045404586d2013c03981650a5e016400e804f008a50e40d2808324ad023e027808f001a480c8d68254811f0014027805506d205ac69e8099009a09440b2816d09da3fa202cd1ad009f01cc453805928e603cc027808f023214ba047c05901e6229ca39804f00e613ec2974059a25a18142fe832f0576412437f8173263e0b0c0958087115500160638341000a0d04063805920924a3c19782bb00e60d040478233067a2a8c0959201028901668f6834100b2480c006405980e60d0406380590089031e063800b068203cc29084dd009a229c1759473011e094409c41a5a4063c640a2c14506c5067631d809882c3024c381413999e6067468341318a2e056c21b86b3055e3644093834525ae1e4c3f08322811b)))) (q (q (ReplayFast.packedGroup 6 0x2dfc5a2822f03ea100c39892d107ae2c442ad8b728057000c00e80ef00562d6c1788437169e14c489d402b85564abc439878b05a20bcc09486f6804f000c250801d15d6008409b8ac1159a29344c7851f1562156c86981ab1b75007e00184a1003e2bac0108ac1159a19e4526401f8006007c7608a94803f000c00f8025970a28bc5dc8b61071e0cf40fa8f68803f0054949885f2072265caea40159452282443f8a148027000c0e38fdb151a2ecc0ab86bb0556004c00f801d002a00945c98027050e02d40778b59175a58942178873086e463468c8b7c804f000c0128b9317664a4c42f90392119009600180131766009414389bd25262c9c42f81650eb640e427e88d0804b2394593855b01aa05c40ae40158006071c0ab8bb3002a2a3200fc00300262ecc5468fdb2bce00564ae84f1164e156ca2b401380062ecc0028347164d000e0098015000601b400b4003802a004c001801f004a01cc013802b15022c6c19c823f0f26419482f402b804e01cc009801d003e0054098802b0aa615545938111045900ae013802500e60054009801f0262297c15582f5086e1a5400186b308d219c43cc92e50a560d040c440278d2a004c0398025003e1acc00a800315622b5c526815b06720ab421b851709b217c42f6803a804b1a5400f96670d2a0054009800315ae01cc01c8b1b230a286a00fc0150026000c039801f15ae2ac432f8ac0803f004c00f8073004a005400180271502297c32f8a6c804f004c3658073003a1a5400a86fb0d561e1c01c82b5005613c40138103160a00b402d80972bca0f84116812503d612da016c015002601cc58280390d96040c37d8787056a000c016842b252a02240db90c302e602b430c81af01d257941164027a512009a016c6ab078a28fa015c6ab002601cc00e843f0d96000c37d9271111e12fc0db8477105a025a013c0150026000c504865f1435007e012801514ee1a5400a801300062dcc039803916222b3400f8a14804b009400a95b900e62c42012c6cb057e1b4400a8013017e000c039814909fa00945828b1b03f20fec4fc81dd00d605f2012c339002608341a092d10fe221ac81e40158056009c009802f002a04ec05a83410006447427c885f220258fc026833b00420abc3e38024805701cc013801300061f1c5818027002600bc00a813b223a217c880886510ce01cc3e380a3016a0d0400e802d0cb610d400990d3114a033458089f31556025c015844b276207ac192928d14b1009e009802f002a04ec05180b500e601b40018139022e024c0908b0d14022ccc2a98350804b02cc5034015804e004c039801d00da000c02384f100c605cc0ac8ced152602b47b580150072186401280a303664c6408a82a90d0612a408c814903d613f402181390126389c3fb87fb0faa1fc45d092cb1619010e00980730006010c07e8697009648a455f404b8d2e1ad4038922916a1010e71387f910d2447200ac013005e009c02e806302e6480c001807315263dac0338ced02b20074089804709e20bcc1a0806d017e330c0b4842b03ba016c04b8043011e0e2c2cd804b0d9249140dd86f9136202648f0805109fa1a4c00a84b1012a048c02980a91c4e1ad415587f5231a203c17686df040a101a031c027008e004c02e801d00da05bc0318cc302d24a54041c09710c6332a031c027008e05bc02e86ab06160374665404780260174039801d00da02fc00186fb2b7a05ec0ba810d0296011c0aa89ad26621b2c3c340479caa14d2013c02f002601cc37d81b5036e0d7403186cb087e02740138185013602440238775030629fc1e494ed1bde116c1d040478026018c0db8027005e026c0da818506ba02449d98047013a577c07c8073003a000c05e848701560134258809509e6084404140ab82e205b405540bd804e00bc009809b036a06dc0c2835d01224eccaf48073003a000c22f8171009a12c40548d0d082204aa041c9d1018a13d404140ab809a12c404a8ce305ea02a64e88777050e5abc4e7409b802603d2023c1b5002606dc0138185005e0d740238091aca22082023c01300e601b400a804c804f06d40db8063013a004c07c84fd087e1b2c017835d035a01cc00e806d005a02fc0e18cf70136025c097882d0146103c215819b01220e9c1df928d03fa07b40238def24c2009c6fa80bd00de00d400a80ab1bfe037c6ec92ee813b004c00e812d01ae0632031c01300062284031803d002600b4017835d036e027405a801300da0304039801d0132013407692670d52208408a8ef301225944a7690b310da0944068409d80c6004c036802d018206b4009801d017e0274207806f015213f40a4406f89f207dc88e4063836e004c02d8063085500be0098003026500b6009801d017e00b4051809b00b600bc0ef877902d257a2017c013005a0074088806d00e601bc0018139005e288c5918ba30676092a017c013000601bc0368073027200b400e811102421164500402d802601bc06c80b5005e00b4009800300da01cc23481170272024c21b865b0fee204400e80970b36049c0878a011666336c22583f30d9248841078050821f37ec246869b050d024e5118b2311822e72017c469002601b400180730272049c36081170a1612a408c802f006a0054511897316462e740498236805b00b400980d908d2000c03780b5021e) (q (ReplayFast.packedGroup 6 0x1d454a82ab01fe00245c2402180360f54007822f0ad5007e304801b8006001c00a8b1b003e015429b8011008a0004010801b0a5e096498f8c0a8043000c00380151636007c008805515ae003c34d8b99196613c444b80e3063d007e00180071732005458d862d001e286c11783e502362a0200ac007063200540178017001e157c0e38a810672042a00dc00f0abe071c06340158006001c007815b0a2a49a2003c00f004e005400f800711d6074a003c027003e08c40038319002a0afc772800f0036110427d86a308161e9c8b3401f8006001c0138319002a0afc772800f0d3e28bc59d8020802b000c00d8007002a009c18c81c71dca293454a8a7713ae0a4c536401b8006001c00a80270632006c10a8fa88037000c0138319000e088c19d800f002e1a5c00a82bf055a07340c987bf0f164b6410e883f02c21b4c56688eb039a08c4156886710ca475c0e28ed0800f006c003801b002a007405a90fd09f600dc227401b8006006c00a80270632003c34d801f067200cc00b83ff00c200aa00fc01b004e0c640198003004e0c647d4401b8006009c007801b002e013402f8339152a22fc052834d2739006e00f8015888e009c18c86fd001e157c27d80150d8e2f3c25e86a319f64e4c05340158006009c18c80152b723ea200ac015001e005c34b84fb088e1bf42af86ab24e208a425f84bb1b6e000c10c86ab09f6009c18c800f0abe07a46ef8d0123da0d640db80bb00350056001800f004e0c644ec80170d2e1abc18e88e911d62b04315852515b64ad47d4821902b20052013c003001e157c0168017088213ec4128143165e244c488803908d227640348873101e00ec01386ab24e212a425f84bb1b6e1b641058ceb090a166c0d0822c804f000c0168825165e005c01c8ab11f520bd453a80268077000c00b800f000e0bec7d44039800620945888ab109f627641ff8887006e049c1ac8e92806f000c298402d904a00b4019c003003a54ac1ac80490a3100b60018ab1165e003c01684fb0da219bc43a88110ace0dfc7328e1101c500b60018ab1005a0aac59786bb001e1a6c2af89d9196619bca7b84f110e60b24351918d05de4b9408e8b110d8e12f414a402d838e297a00ac6af167221cc4078875102211ac57d83eb1186158c2d880e08027444c582400f8006004c00b800f1c262ecc0028055050e18b4424811b1519003e0018013002e1a5400a80070ef2007400c8223005a01340888099048e0cec116800f13b208640199124801f001c00c801d022208b434a8003000e006435389d9224a410427883d1099a00cc37e84411fae03cc0b1913b090a003a019c007003207e2017c00300fe2c6a016c0030ef200bc00b40158006004c00b8695002a2bac54a802d165e0ce4019824513b259ac15582f50d6a1e2c8c6821d05a60bbc0e882ec806700540168017000600be34a81e8805b000c00a80170d2a01544128a2f004a2e641178c9f0a46219cabb8b60802b000c00a8fa9149a20948558a80802b000c00b86af0d2a005418c8339055a2764a794015802a005c017802d002e1abc34a80050c5a48d2017c015002e0cf40168055104a00848558a1a805b29d455882f5004f000c488891315621abc234869513b22c14034862b0a4a21d443988531cd61f548c6880f0776030c0c5868b05d9005600180170d2a00540138fa914ea00b4772833903be2cbc5588b1105ea59ec58d84fb063e12a4818847b043e21441a0879125c900b600180271f52005405186a7002e00b40178ab105fa219481e402f8d2a0c7456691210e0500b600180271f52005c34a802b80062e1457586c1165e27646c8823f17321e4c832803724f1009e00188250a5a085c01140258006574200ac003002a2a5401280551cfe0132012c0032b722cba00ac003002e00547d4804d000629d419c8ab116220bd44ec86af21e6476c43940158006005c3578695000a0154acf813701c6579c00882cc8027071c0098015004a009c0158ff50d6e00b4001861f07e21ae4082807b036a0c7c27884fb11aa015c2ae870c805b009400a81b7053a02eca458c78805700941f8802b053a130c01f402b8d8e00ac0128617005a00bc137860d047208f492682671b260af4084810d195d00be01283f101761ae403c93a300f500b600183590057009430b823b0a6e013c022800104d64f040ec80bb017200cc1c2807900b9009e0018027170a00ac5cc8a950d3a59f45b0402b8006009c5c28a9515d6009400a86a11fea2d84a458a9d17720e3c0158b2f06720cb47e584f1108d00ae0018309013e43ba013c027104a000c54a8aeb165e0cb42788896804f000c54a8aeb004a009c015832d165d00ae0018008804b000c00a8025152a28bc19e802b193e188c11788251732009c57c92928057000c0128a95145e2cbc83493a70fe215ca013c003205d00960018027002a187c0128ee500561a744ec94f68057275c68b8a5e804b009c00a800527ca21c4397802513ae08bc1478bd914d900968358025113d009e001801515d6008409b8a4d004e001409e402780060054575861f0e2a2ac2012c4f10ab613b200fc0c90a310056001801d0146061c02080e501ee03bc301861b0f46072c04b8775094231646b8811f003e13c40138015004a2a5200ac01d01de005476086bb003a03bc34e833d0056) (ReplayFast.packedGroup 5 0x7c42f84112072016400a401f89f201bc2a68a01002e20043ff834d0e5e40e4838865d0e21004e003809905160a3427c80290042007c88e806f10ca21a4207841d101e1ccc04b81d50a96166c06b8013095e08b463e91f927961cea007c007003a00c404b800f01ce1a8c1318027097a00f4002805d062613e4342803712c900c600784bd007a00c2013c00f097a00f401380318dda0172013c0070062003c25e803d0d46039c00e8097004e011402e86e508a61a440198172804f001c00e800f097a00f401d400f8a32001c351801d008200c400781b5036e118c03283c501f5003e003801d000a003c013802503c1009e00386a301ce021c42680cf000a03ac0788025007214f422882c51baa3c0472c8e6d1be1003e0208031000a0dbc013800f03c101060028041000e1a8c00e81b5036e01940a7817701f5010601284448033001c006c019003a010402181b7044a00b40064043800e007400c803a8083001c0a38041078a0f2404b400b94220cec5864007800a522c40a80050842522c003800b25fa05c40b680991b9a350c7698e31009a065c7668fe506ba3eda003c0050842522c0038f1700ba480c769817302fe1f3a003c08d000e31aa001c00301b50106001839c807f000c4cc403b800654aa01cc0030a2900ce00186868063000c0d8402f8006280a016c00306b100ae0018b0e8053000c5a04027800614b2012c0030a5d0086001892a803f000c493401b800629ca00bc003148500560018a128027000c59a400f88561a8c0454009842a13ec15b40078006446a000c0030d3a00140038009001e284c02a807720e221a43998011008a0004009923901aa19ec3418623153a095c97085488027000c002907110ce1f2c03b80550a5e2d5c04283d52cce02c45a687c307f1003e34e80af00090026001869d000a266c27c907111ca219cb2b8b0e800f1a74002835524264b3a002c013000a001c00b800f0d36006c43c886510be1e2c81c80090a3a4bc2004c0030026002400380550032005c0078aeb152a28bc01281c08027000c00d801500262cba003c00f0d36002400d80150abe154c36881c70d46039c0038a5f156229d407f8b11087e1b1c70882df14fe144a003c003003613dc00f80090022017418a80a1039e1bb406986e301ce1a8c0a68007038e003c34d85530a5e00a44d58101026e00c43c280fe803f000c004801100ba039c351814d000a071c00e801b000e003c2af82df012e14b48698c2b0542192c0dc8025006218b448f4009800600540048b2f0036001c136911305a9002600180450002004400d8007001e154c34d801f15d6188c03b8021145e))) (q (ReplayFast.packedGroup 4 0xc007807d009a00d419e8000802300340058003000a001c00e84f90b4639ba006c007001a004402680130672006c3e380048027001c001805d0016003c00e80132c3e330c01180cb004a059421580828027004400287c7005500460078019006a013419c833d0052015400b400b809a001428880050a1e002c00a833b067a00ac08d801a8017001c0078003003a0da402a802c8007001c00e8005036e004400184fd007e00e42878511088e00ac0b3816d02d601342d3833b1afa0052001c003001e001400f804d000e007404c82510676091400881b7036a06b427c82210026002c1aa8e6e803f001c30d8603003a001400780110132000c00f80c504fa0084389871510e244bc58640218022079c015401f836e032c0018dd5004a007c679816b02e251d200fc007003a0264128804c8007001c00881b7001e007c05b80cb0042000c01380c519e600c40178349005a3712018c007003a02640db80cb002206b402c835510ee37143af835d034e01342e88db2804f2a6400a4003803e00840db80cb000a180c0b5817128ea000c0129145140d008600381b701960014301801d09f235c418b817128ea0094211401f800e06dc00f817d2bd2041a00fc007002206dc0da81ad001e00740028021081e007a010c007012e075406b82872d12) (q (ReplayFast.packedGroup 1 0x1c0068011001e00045868003003a00141b4805d068258f4438872f0102002c8d380091645002e003830b003a13e40ff924f03c62cca000c0070016) (ReplayFast.packedGroup 0 0x1c00e800300020da418c802c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35609 : (runProg 6 (evenMask 217) (s35609,get4 s35609 0) p35609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h62 h64 h74 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R (R Z7822 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z970,Z5112,Z970,Z970⟩,⟨Z1986,(R Z6118 u74 74),Z1986,Z1986⟩,⟨(R u117 Z2743 117),(R Z7098 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z165 68),Z4126,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1151 23),(R Z5390 u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2219,(R (R Z6492 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4358 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1417 u32 32),(R Z5533 u103 103),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2403,Z6751,Z2403,Z2403⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R Z7450 u94 94),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4652 u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1736 u42 42),(R Z5798 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,(R Z6936 u94 94),Z2623,Z2623⟩,⟨Z3543,(R (R Z7631 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3792,(R (R Z7847 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z5168,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z2044 38),Z6214,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u53 Z2809 53),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4172,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1224,Z5409,Z1224,Z1224⟩,⟨Z2238,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2238,Z2238⟩,⟨(R u121 Z2974 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4408,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1470 u61 61),Z5562,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u15 Z2419 15),Z6809,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3260 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4676,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨Z2671,(R Z6972 u94 94),Z2671,Z2671⟩,⟨Z3586,(R (R Z7684 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3831,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5189,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6302,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z2883 u54 54) u64 64),Z7182,(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4288 u112 112),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1289,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1289,Z1289⟩,⟨Z2276,Z6662,Z2276,Z2276⟩,⟨(R u57 Z3015 57),Z7337,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4536 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,Z5585,Z1553,Z1553⟩,⟨Z2465,(R (R Z6868 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3357,(R Z7528 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),Z4712,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z5853,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z7005,Z2695,Z2695⟩,⟨Z3642,(R Z7736 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3874,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1114,Z5334,Z1114,Z1114⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6402,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2917 57),Z7211,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4326 u91 91) u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1338 u74 74),(R Z5487 u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2332,(R (R Z6710 u64 64) u128 128),Z2332,Z2332⟩,⟨Z3086,Z7412,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z633 78),(R Z4622 u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1649 96),(R (R Z5737 u103 103) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2576,(R Z6907 u94 94),Z2576,Z2576⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩,⟨⟨Z905,(R Z5088 u91 91),Z905,Z905⟩,⟨(R u38 Z1926 38),Z6006,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2716,(R Z7050 u74 74),Z2716,Z2716⟩,⟨Z3718,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R (R Z7831 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R Z5141 u103 103) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2000,(R Z6142 u74 74),Z2000,Z2000⟩,⟨(R u117 Z2748 117),(R Z7112 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4134,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5394,Z1182,Z1182⟩,⟨Z2223,Z6514,Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R Z7252 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4380 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),(R Z5537 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2407,Z6773,Z2407,Z2407⟩,⟨(R u62 (R (R Z3183 u54 54) u61 61) 62),(R (R Z7460 u64 64) u128 128),(R u62 (R (R Z3183 u54 54) u61 61) 62),(R u62 (R (R Z3183 u54 54) u61 61) 62)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4657 u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u106 Z1752 106),Z5804,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,Z6943,Z2645,Z2645⟩,⟨Z3563,Z7640,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R (R Z7852 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z5173 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6234,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7146 u74 74),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4186,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,Z5416,Z1235,Z1235⟩,⟨Z2242,Z6606,Z2242,Z2242⟩,⟨(R u121 Z2981 121),Z7288,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z517,Z4418,Z517,Z517⟩,⟨Z1485,(R Z5567 u112 112),Z1485,Z1485⟩,⟨(R (R Z2448 u103 103) u112 112),Z6823,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3321,Z7498,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1822 4),Z5834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,(R (R Z6981 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3594,(R Z7692 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1081,(R Z5318 u91 91),Z1081,Z1081⟩,⟨(R u121 Z2123 121),Z6334,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z7190,Z2897,Z2897⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4293,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1299,(R (R Z5461 u91 91) u103 103),Z1299,Z1299⟩,⟨(R Z2293 u112 112),(R (R Z6670 u64 64) u128 128),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z3036 121),(R Z7359 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4544 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z5721 u103 103),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R Z2475 u64 64),(R (R Z6882 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3376,(R (R Z7551 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z859,Z4727,Z859,Z859⟩,⟨(R u68 Z1860 68),Z5859,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2700,(R (R Z7021 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3672,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z5339,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z7219,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4341 u91 91) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5491 u91 91) u112 112),Z1349,Z1349⟩,⟨Z2344,Z6718,Z2344,Z2344⟩,⟨Z3093,Z7421,Z3093,Z3093⟩⟩,⟨⟨(R Z651 u79 79),Z4628,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5743 u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2597,Z6913,Z2597,Z2597⟩,⟨Z3472,(R Z7590 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z914,(R (R Z5095 u91 91) u112 112),Z914,Z914⟩,⟨(R u38 Z1933 38),(R (R Z6026 u64 64) u128 128),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u53 Z2728 53),(R Z7071 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3726,(R (R Z7793 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R (R Z7836 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5145 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u38 Z2032 38),(R Z6162 u74 74),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2752 117),(R Z7123 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4158,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1189 23),(R Z5399 u112 112),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2228,(R Z6538 u94 94),Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7261,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4393 u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1436,(R Z5552 u112 112),Z1436,Z1436⟩,⟨(R u15 Z2411 15),Z6782,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4662 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1787,Z5815,Z1787,Z1787⟩,⟨Z2660,(R Z6949 u94 94),Z2660,Z2660⟩,⟨Z3572,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z5178,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6266,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2833 117),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z228,Z4258,Z228,Z228⟩,⟨(R u57 Z1251 57),(R (R Z5424 u91 91) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2263 u42 42),Z6630,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3001 57),(R Z7297 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4522 u103 103),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),Z5572,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6833,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3335,(R Z7512 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z767 15),Z4694,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1831 4),(R Z5840 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z6989,Z2681,Z2681⟩,⟨Z3601,(R (R Z7711 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z5322 u91 91),Z1090,Z1090⟩,⟨(R u106 Z2163 106),Z6350,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z2906 u128 128),Z7194,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4301,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R Z5476 u91 91),Z1310,Z1310⟩,⟨(R Z2316 u61 61),Z6680,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3052,(R (R Z7382 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),Z4598,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u23 Z1571 23),(R Z5727 u103 103),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R Z2480 u64 64),(R Z6892 u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3415,(R (R Z7565 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z887,(R Z5077 u103 103),Z887,Z887⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨Z2705,Z7031,Z2705,Z2705⟩,⟨Z3682,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R Z5370 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7226 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4349 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,(R Z5496 u91 91),Z1367,Z1367⟩,⟨Z2348,Z6725,Z2348,Z2348⟩,⟨(R Z3100 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4636,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1663 1),(R Z5751 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6920,Z2602,Z2602⟩,⟨Z3495,Z7601,Z3495,Z3495⟩⟩,⟨⟨(R u23 Z922 23),(R Z5101 u91 91),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u38 Z1942 38),Z6042,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2735 53),(R Z7079 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,Z7803,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R (R Z7841 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5162,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2038,Z6174,Z2038,Z2038⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R Z7131 u74 74) u94 94),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z180 1),Z4166,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1219 96),Z5404,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,(R Z6556 u94 94),Z2234,Z2234⟩,⟨(R u57 Z2950 57),Z7269,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4400,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1447,Z5556,Z1447,Z1447⟩,⟨Z2415,Z6800,Z2415,Z2415⟩,⟨Z3256,Z7481,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z720 15),(R Z4671 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1799,(R Z5822 u112 112),Z1799,Z1799⟩,⟨Z2665,Z6965,Z2665,Z2665⟩,⟨Z3579,(R (R Z7672 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5183,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2099 57),Z6286,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2859,(R (R (R Z7172 u64 64) u74 74) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z262 78),Z4283,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1279 121),(R Z5428 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u42 42),(R (R Z6650 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3011 57),Z7304,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4528 u103 103) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 Z1507 62),Z5578,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2458,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2458,Z2458⟩,⟨Z3351,(R Z7522 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4705,Z811,Z811⟩,⟨(R u4 Z1837 4),(R Z5846 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,(R Z6997 u94 94),Z2690,Z2690⟩,⟨Z3620,(R (R Z7726 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1101 u54 54),(R Z5329 u103 103),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u106 Z2176 106),Z6382,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2910 u128 128),Z7199,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4310,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1329,(R Z5482 u91 91),Z1329,Z1329⟩,⟨(R Z2321 u61 61),(R (R Z6700 u64 64) u128 128),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3073 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,Z4609,Z599,Z599⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5732 u103 103) u112 112),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6901,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z7576,Z3422,Z3422⟩⟩,⟨⟨Z897,Z5082,Z897,Z897⟩,⟨(R u53 Z1888 53),Z5978,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2710,(R Z7038 u74 74),Z2710,Z2710⟩,⟨Z3688,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1134 23),Z5384,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2214,Z6469,Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z7235,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,(R Z4354 u91 91),Z384,Z384⟩,⟨Z1404,(R Z5502 u91 91),Z1404,Z1404⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6740 u74 74),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R Z3104 u128 128),Z7442,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4647,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u65 Z1700 65),Z5793,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6929,Z2609,Z2609⟩,⟨Z3538,Z7620,Z3538,Z3538⟩⟩,⟨⟨(R Z966 u87 87),(R Z5108 u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R u38 Z1949 38) u54 54),(R (R Z6098 u64 64) u128 128),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u117 Z2739 117),(R Z7091 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R (R Z7814 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R (R Z7826 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z5114,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1990,(R Z6126 u74 74),Z1990,Z1990⟩,⟨(R u117 Z2744 117),(R Z7099 u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z166 68),Z4128,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1153 23),Z5391,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2220,(R Z6494 u94 94),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z7248 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4359 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1418,(R Z5534 u103 103),Z1418,Z1418⟩,⟨Z2404,Z6758,Z2404,Z2404⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R (R Z7452 u64 64) u94 94) u128 128),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4653 u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u106 Z1740 106),(R Z5799 u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2634,Z6937,Z2634,Z2634⟩,⟨Z3546,(R (R Z7632 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3795,(R (R Z7848 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z5169,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 Z2046 38),Z6226,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7139 u74 74),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4174,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),Z5411,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2239,Z2239⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7284,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4410,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1471 u61 61),Z5563,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u15 Z2420 15),Z6810,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3261 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),Z4678,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1816 u103 103),Z5829,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2672,Z6975,Z2672,Z2672⟩,⟨Z3589,(R (R Z7686 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3832,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u87 87),Z5191,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6322,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2891,Z7184,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z290 15),Z4290,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1293,(R (R Z5458 u91 91) u103 103),Z1293,Z1293⟩,⟨Z2278,Z6664,Z2278,Z2278⟩,⟨(R u121 Z3026 121),(R (R Z7342 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4538 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u23 Z1564 23),(R Z5717 u103 103),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2467,(R (R Z6873 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3359,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),Z4718,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5854,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,Z7006,Z2697,Z2697⟩,⟨Z3647,(R Z7737 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3875,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1115,Z5335,Z1115,Z1115⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6406,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2918 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4328 u91 91) u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5488 u91 91) u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2334,(R (R Z6712 u64 64) u128 128),Z2334,Z2334⟩,⟨Z3087,Z7414,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z634 78),(R Z4623 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5738 u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2581 u54 54),Z6908,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3469,(R (R Z7587 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z908,(R (R Z5091 u91 91) u103 103),Z908,Z908⟩,⟨(R u38 Z1928 38),Z6010,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2717,(R (R (R Z7052 u64 64) u74 74) u128 128),Z2717,Z2717⟩,⟨Z3719,(R (R Z7781 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R (R Z7832 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z5142 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2001,(R Z6146 u74 74),Z2001,Z2001⟩,⟨(R u117 Z2749 117),(R Z7115 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4146 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1183 23),Z5396,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2224,Z6524,Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z7253 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4388,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z5538 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2408 15),(R (R Z6778 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3211,Z7462,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z713 15),(R Z4658 u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1761 u102 102),Z5807,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2646,(R (R Z6945 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3566,Z7641,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5174 u112 112),Z1018,Z1018⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6250,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2820 53),(R Z7150 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4188,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),(R (R Z5420 u91 91) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6622,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7289 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4419,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,(R Z5568 u112 112),Z1487,Z1487⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6826,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3323,(R (R Z7500 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),Z4690,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1825 4),Z5836,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,(R Z6982 u94 94),Z2678,Z2678⟩,⟨Z3595,(R Z7693 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1084,(R Z5319 u91 91),Z1084,Z1084⟩,⟨(R u121 Z2125 121),Z6342,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z7191,Z2898,Z2898⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4294,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1300,(R Z5473 u91 91),Z1300,Z1300⟩,⟨Z2295,(R (R Z6672 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4552 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u23 Z1568 23),(R Z5722 u103 103),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R Z2477 u64 64),(R (R Z6883 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3378,(R (R Z7556 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z864,Z4728,Z864,Z864⟩,⟨(R u68 Z1862 68),Z5861,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2701,Z7023,Z2701,Z2701⟩,⟨Z3675,(R Z7748 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R Z5365 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2191,Z6426,Z2191,Z2191⟩,⟨(R u57 Z2926 57),Z7220,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4343 u91 91) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,(R (R Z5493 u91 91) u112 112),Z1358,Z1358⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨Z3094,(R (R Z7422 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z680 78),Z4629,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5744 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2598,Z6914,Z2598,Z2598⟩,⟨Z3489,(R Z7594 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z915,(R Z5096 u91 91),Z915,Z915⟩,⟨(R u38 Z1935 38),(R (R Z6028 u64 64) u128 128),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2729 53),(R Z7074 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,(R (R Z7795 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7837,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5147 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u38 Z2033 38),(R (R (R Z6166 u64 64) u74 74) u128 128),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2780 117),(R Z7124 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4161 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1192 23),(R Z5400 u112 112),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2230,(R Z6542 u94 94),Z2230,Z2230⟩,⟨Z2946,Z7262,Z2946,Z2946⟩⟩,⟨⟨(R Z461 u14 14),(R Z4395 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1438 96),Z5553,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2412,Z6787,Z2412,Z2412⟩,⟨(R (R Z3235 u61 61) u64 64),Z7474,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4663 u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1788,(R Z5817 u112 112),Z1788,Z1788⟩,⟨Z2661,Z6953,Z2661,Z2661⟩,⟨Z3574,(R (R Z7659 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5179,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6270,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2834 117),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u38 Z244 38),(R Z4270 u103 103),(R u38 Z244 38),(R u38 Z244 38)⟩,⟨(R u121 Z1268 121),(R Z5425 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u42 42),Z6634,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),Z7298,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4524 u103 103),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),Z5574,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6838 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4696,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1833 4),(R Z5842 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,(R (R Z6991 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3602,(R (R Z7717 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5323 u91 91),Z1093,Z1093⟩,⟨(R u106 Z2164 106),Z6358,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2907 u128 128),Z7196,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4302,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,(R Z5477 u91 91),Z1311,Z1311⟩,⟨(R Z2318 u61 61),Z6682,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3061,(R (R Z7387 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z590 68),Z4601,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1572 15),(R Z5728 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6895 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z7566 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z888,Z5079,Z888,Z888⟩,⟨(R u53 (R u38 Z1874 38) 53),Z5870,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2706,(R (R Z7033 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3683,(R Z7755 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R Z5372 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R (R Z6446 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u121 Z2930 121),(R Z7228 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4350 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5498 u91 91),Z1394,Z1394⟩,⟨(R u38 Z2350 38),(R (R Z6730 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3101 u128 128),Z7436,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4639,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5789 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6923,Z2605,Z2605⟩,⟨Z3527,Z7602,Z3527,Z3527⟩⟩,⟨⟨(R u23 Z930 23),(R Z5104 u103 103),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6065,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R Z7081 u64 64) u74 74) u128 128),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R (R Z7842 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z5165 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2039,Z6190,Z2039,Z2039⟩,⟨Z2806,(R (R Z7132 u74 74) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z182 1),Z4168,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1221,Z5405,Z1221,Z1221⟩,⟨Z2235,(R Z6560 u94 94),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2951 57) 62),(R (R Z7271 u64 64) u128 128),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4402,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1450,(R Z5559 u112 112),Z1450,Z1450⟩,⟨(R u15 Z2416 15),Z6803,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3257,(R (R Z7482 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z721 15),(R Z4672 u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1805,Z5824,Z1805,Z1805⟩,⟨Z2666,Z6967,Z2666,Z2666⟩,⟨Z3582,(R (R Z7677 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z5184,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2100 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2878,Z7173,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z268 78),Z4284,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1280 121),(R Z5430 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2270 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3012 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4530 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u62 Z1509 62),Z5580,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2459,Z6850,Z2459,Z2459⟩,⟨Z3352,(R Z7525 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z5847 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,(R Z6998 u94 94),Z2691,Z2691⟩,⟨Z3633,(R (R Z7729 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3866,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1103,Z5331,Z1103,Z1103⟩,⟨(R u106 Z2179 106),Z6394,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2911 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4312,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5483 u91 91),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2322,(R (R Z6705 u64 64) u128 128),Z2322,Z2322⟩,⟨(R Z3074 u64 64),(R (R Z7396 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4611,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1637 96),(R (R Z5733 u103 103) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6902,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R (R Z7577 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z899,Z5084,Z899,Z899⟩,⟨(R u117 Z1914 117),Z5986,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2713,(R Z7040 u74 74),Z2713,Z2713⟩,⟨Z3691,(R Z7763 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3914 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1135 23),Z5386,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2215,Z6470,Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z7236,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R Z4355 u91 91),Z387,Z387⟩,⟨Z1409,(R Z5503 u91 91),Z1409,Z1409⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6742 u74 74),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z4648,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u65 Z1703 65),Z5795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R (R Z6931 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3539,(R (R Z7622 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R Z967 u91 91),Z5109,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R Z6100 u64 64) u128 128),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u117 Z2740 117),(R Z7092 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R (R Z7816 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,Z7827,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z5139 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1995,(R (R Z6130 u74 74) u94 94),Z1995,Z1995⟩,⟨(R u117 Z2745 117),(R Z7104 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4130 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u23 Z1154 23),Z5392,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2221,Z6506,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R Z7250 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4366 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),(R (R Z5535 u103 103) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2405 15),Z6761,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7457,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4654 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1741,(R Z5801 u112 112),Z1741,Z1741⟩,⟨Z2635,Z6940,Z2635,Z2635⟩,⟨Z3547,(R Z7633 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3797,(R (R Z7850 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5171,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2047,(R (R Z6230 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u53 Z2817 53),(R (R (R Z7144 u64 64) u74 74) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4178,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),Z5412,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,(R (R Z6598 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2976 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4412,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1472 u61 61),Z5565,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u15 Z2421 15),(R (R Z6817 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3263,(R Z7491 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1817 u103 103),Z5831,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2673,Z6976,Z2673,Z2673⟩,⟨Z3591,(R (R Z7687 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨Z1076,(R Z5313 u91 91),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6326,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2892,Z7185,Z2892,Z2892⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4291,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1294,(R (R Z5459 u91 91) u103 103),Z1294,Z1294⟩,⟨(R u106 Z2282 106),Z6666,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3027 121),(R (R Z7352 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4540 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1565 15),(R (R Z5718 u103 103) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2469,(R (R Z6877 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3373,(R (R Z7538 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),Z4720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z5856,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2698,(R (R Z7008 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3651,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3876,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1118,Z5336,Z1118,Z1118⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6414,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2920 57),Z7215,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4334 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5489 u91 91) u112 112),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,⟨Z3088,Z7415,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z635 78),(R Z4624 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5739 u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2582 u54 54),Z6910,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3470,(R Z7588 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z911,(R Z5093 u91 91),Z911,Z911⟩,⟨(R u38 Z1929 38),Z6020,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2718,(R (R (R Z7067 u64 64) u74 74) u128 128),Z2718,Z2718⟩,⟨Z3721,(R (R Z7786 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,Z7834,(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R Z5143 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2003,(R Z6150 u74 74),Z2003,Z2003⟩,⟨(R u117 Z2750 117),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4148 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1185 23),(R Z5397 u112 112),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2225,Z6526,Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R Z7254 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4390,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1433 96),(R Z5539 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2409,Z6780,Z2409,Z2409⟩,⟨(R (R Z3232 u61 61) u64 64),Z7466,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4660 u112 112),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1765,Z5811,Z1765,Z1765⟩,⟨Z2649,Z6946,Z2649,Z2649⟩,⟨Z3568,(R (R Z7642 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5175 u112 112),Z1023,Z1023⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6256 u94 94),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R (R Z7151 u64 64) u74 74) u128 128),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4254 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z5422 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R (R Z6626 u64 64) u128 128),Z2259,Z2259⟩,⟨Z2999,(R (R Z7291 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z541 u79 79),Z4420,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u94 94),(R Z5569 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6828 u64 64) u128 128),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3324,Z7509,Z3324,Z3324⟩⟩,⟨⟨Z758,Z4692,Z758,Z758⟩,⟨(R u4 Z1827 4),(R Z5838 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z6986,Z2679,Z2679⟩,⟨Z3596,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R (R Z5320 u91 91) u112 112),Z1087,Z1087⟩,⟨(R u121 Z2126 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,(R Z7192 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4296,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1302,(R (R Z5474 u91 91) u112 112),Z1302,Z1302⟩,⟨Z2302,Z6674,Z2302,Z2302⟩,⟨(R u121 Z3039 121),Z7367,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4590,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),(R Z5724 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2478 u64 64),(R Z6884 u74 74),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3412,(R (R Z7560 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z882,(R Z5073 u91 91),Z882,Z882⟩,⟨(R u68 Z1863 68),Z5863,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2703,(R (R Z7026 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3677,(R Z7749 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R (R Z5366 u103 103) u112 112),Z1125,Z1125⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z7221,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4344 u91 91) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,(R Z5494 u91 91),Z1363,Z1363⟩,⟨Z2346,Z6720,Z2346,Z2346⟩,⟨Z3098,Z7428,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z682 78),Z4632,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5747 u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2599,(R (R Z6916 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3491,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z916,(R Z5098 u91 91),Z916,Z916⟩,⟨(R u38 Z1937 38),Z6034,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2731 53),(R Z7076 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R (R Z7796 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,Z7838,(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5158 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u38 Z2034 38),(R (R (R Z6168 u64 64) u74 74) u128 128),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2783 117),(R (R (R Z7127 u64 64) u74 74) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z175,(R Z4162 u112 112),Z175,Z175⟩,⟨Z1198,(R Z5402 u112 112),Z1198,Z1198⟩,⟨Z2232,(R Z6546 u94 94),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2947 57) 62),(R (R Z7264 u64 64) u128 128),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4396 u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),Z5554,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2413,(R (R Z6792 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3237 u61 61),Z7477,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4664 u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1789,(R Z5819 u112 112),Z1789,Z1789⟩,⟨Z2662,(R (R Z6958 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3575,Z7661,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5180,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2083,Z6274,Z2083,Z2083⟩,⟨(R u117 Z2843 117),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4272 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5426 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2265 u42 42),Z6642,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3003 57),Z7301,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z546,(R (R Z4525 u103 103) u112 112),Z546,Z546⟩,⟨Z1499,Z5576,Z1499,Z1499⟩,⟨Z2455,(R Z6839 u94 94),Z2455,Z2455⟩,⟨Z3339,Z7518,Z3339,Z3339⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4697,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1834 4),(R Z5843 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,(R Z6992 u94 94),Z2684,Z2684⟩,⟨Z3603,Z7720,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u54 54),(R Z5324 u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u106 Z2167 106),(R Z6362 u94 94),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2908,Z7197,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z340 4),Z4303,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R Z5478 u91 91),Z1313,Z1313⟩,⟨(R Z2319 u61 61),(R (R Z6686 u64 64) u128 128),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3068,(R (R Z7391 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u68 Z592 68),Z4602,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R Z5729 u103 103),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6898 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7567,Z3418,Z3418⟩⟩,⟨⟨Z890,Z5080,Z890,Z890⟩,⟨(R u53 (R u38 Z1879 38) 53),Z5954,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2707,(R (R Z7035 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3684,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3884,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1130 23),Z5382,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2210,(R (R Z6448 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2931 121),Z7232,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4352 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1398,(R Z5499 u91 91),Z1398,Z1398⟩,⟨(R u62 Z2351 62),(R Z6733 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3102,Z7438,Z3102,Z3102⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4640,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6926,Z2607,Z2607⟩,⟨Z3531,(R (R Z7604 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u23 Z935 23),Z5106,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R u38 Z1947 38) u54 54),Z6078,(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u117 Z2737 117),(R Z7087 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R (R Z7807 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7844,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5166,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z2041 38),(R Z6196 u94 94),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u53 Z2807 53),(R (R Z7133 u74 74) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4169,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1222 96),Z5407,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2236,(R Z6562 u94 94),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z7277 u64 64) u128 128),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z493,Z4404,Z493,Z493⟩,⟨Z1455,Z5560,Z1455,Z1455⟩,⟨(R u15 Z2417 15),(R (R Z6805 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3258 u128 128),Z7483,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4673,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1813 u103 103),Z5825,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2667,Z6968,Z2667,Z2667⟩,⟨Z3583,Z7680,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5186,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2102 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2880 u54 54) u64 64),(R Z7178 u94 94),(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4286 u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1282 u91 91),(R (R Z5455 u91 91) u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2271 106),Z6654,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3013 57),(R (R Z7319 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4532 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 Z1518 62),Z5581,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2461,(R (R Z6855 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3353,(R Z7526 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),Z4708,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z5849 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2693,Z2693⟩,⟨Z3637,(R (R Z7731 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3868,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1105,Z5332,Z1105,Z1105⟩,⟨(R u106 Z2183 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2914 57),Z7202,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4314 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1336 u94 94),(R Z5484 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2323,(R (R Z6706 u64 64) u128 128),Z2323,Z2323⟩,⟨(R Z3075 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4618,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1638 96),(R (R Z5734 u103 103) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6904,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,(R Z7578 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z901,Z5085,Z901,Z901⟩,⟨(R u117 Z1917 117),(R Z5990 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2714,(R Z7044 u74 74),Z2714,Z2714⟩,⟨Z3692,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3915 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1137 23),Z5387,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2216,Z6486,Z2216,Z2216⟩,⟨(R u121 Z2935 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4356 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,(R Z5505 u91 91),Z1410,Z1410⟩,⟨Z2401,(R (R (R Z6747 u64 64) u74 74) u128 128),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7444 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4649 u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1706,(R Z5796 u112 112),Z1706,Z1706⟩,⟨Z2611,Z6933,Z2611,Z2611⟩,⟨Z3540,(R (R Z7626 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5110,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1982,(R Z6110 u74 74),Z1982,Z1982⟩,⟨(R u117 Z2741 117),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3756,(R (R Z7817 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R (R Z7829 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z5140 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1998,(R Z6134 u74 74),Z1998,Z1998⟩,⟨(R u117 Z2747 117),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4132 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1155 23),Z5393,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2222,Z6510,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7251 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4368 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R Z5536 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2406,(R (R Z6763 u64 64) u128 128),Z2406,Z2406⟩,⟨(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z7458,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4656 u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u106 Z1746 106),Z5803,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,Z6942,Z2639,Z2639⟩,⟨Z3550,Z7638,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7851 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5172 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2055,(R (R Z6232 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u53 Z2818 53),(R Z7145 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4180,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1231 u87 87),Z5414,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2241,(R (R Z6600 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7287,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4417,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1473 u61 61),(R Z5566 u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2439,(R Z6819 u94 94),Z2439,Z2439⟩,⟨Z3317,Z7492,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z729 15),Z4682,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨Z2674,Z6979,Z2674,Z2674⟩,⟨Z3593,(R Z7691 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1078,(R (R Z5316 u91 91) u103 103),Z1078,Z1078⟩,⟨(R u121 Z2121 121),Z6330,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,(R (R Z7187 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4292,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1296,(R (R Z5460 u91 91) u103 103),Z1296,Z1296⟩,⟨(R u106 Z2284 106),(R (R Z6669 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3028 121),(R Z7353 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4543 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,(R Z5719 u103 103),Z1566,Z1566⟩,⟨Z2472,(R (R Z6880 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),Z4726,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),Z5857,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2699,(R (R Z7015 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3671,(R Z7742 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,Z5337,Z1121,Z1121⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6418,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2921 57),(R Z7217 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4340 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,(R (R Z5490 u91 91) u112 112),Z1346,Z1346⟩,⟨Z2342,Z6717,Z2342,Z2342⟩,⟨Z3092,Z7417,Z3092,Z3092⟩⟩,⟨⟨Z644,Z4626,Z644,Z644⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5740 u103 103),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2585 u54 54),Z6911,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3471,(R Z7589 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z913,(R Z5094 u91 91),Z913,Z913⟩,⟨(R u38 Z1931 38),Z6022,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u53 Z2726 53),(R Z7069 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3722,(R (R Z7790 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7835,(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5144 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,(R Z6160 u74 74),Z2030,Z2030⟩,⟨(R u117 Z2751 117),(R Z7122 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4154,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1186 23),(R Z5398 u112 112),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2226,(R (R Z6532 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 Z2944 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1435,(R Z5541 u103 103),Z1435,Z1435⟩,⟨(R u15 Z2410 15),Z6781,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7468,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4661 u112 112),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1782,Z5813,Z1782,Z1782⟩,⟨Z2659,Z6947,Z2659,Z2659⟩,⟨Z3570,(R Z7649 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5177 u112 112),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6258,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z225,(R Z4256 u91 91),Z225,Z225⟩,⟨(R u57 Z1248 57),(R Z5423 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,(R (R Z6628 u64 64) u128 128),Z2261,Z2261⟩,⟨(R u57 Z3000 57),(R (R Z7292 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4520 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1496 u94 94),(R Z5571 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6829 u94 94),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3331,(R (R Z7511 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z765 15),Z4693,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1828 4),(R Z5839 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z6988,Z2680,Z2680⟩,⟨Z3599,(R (R Z7704 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z5321 u91 91),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,Z7193,Z2904,Z2904⟩⟩,⟨⟨Z334,Z4298,Z334,Z334⟩,⟨Z1305,(R Z5475 u91 91),Z1305,Z1305⟩,⟨Z2308,Z6678,Z2308,Z2308⟩,⟨(R Z3050 u91 91),(R (R Z7369 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4594 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R Z5725 u103 103) u112 112),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R Z2479 u64 64),(R Z6888 u74 74),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3413,(R (R Z7563 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z885,Z5074,Z885,Z885⟩,⟨(R u68 Z1864 68),Z5865,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2704,(R (R Z7030 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3680,(R Z7751 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),(R Z5369 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z6440,Z2196,Z2196⟩,⟨(R u57 Z2928 57),Z7222,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4346 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,(R Z5495 u91 91),Z1364,Z1364⟩,⟨Z2347,(R Z6721 u94 94),Z2347,Z2347⟩,⟨(R Z3099 u128 128),Z7431,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4634,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1659,(R Z5749 u103 103),Z1659,Z1659⟩,⟨Z2601,Z6917,Z2601,Z2601⟩,⟨Z3493,Z7597,Z3493,Z3493⟩⟩,⟨⟨Z917,(R Z5099 u91 91),Z917,Z917⟩,⟨(R u38 Z1939 38),Z6038,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 Z2732 53),(R Z7077 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,(R (R Z7802 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R (R Z7839 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5159,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2036,Z6170,Z2036,Z2036⟩,⟨(R u117 Z2786 117),(R (R Z7128 u74 74) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4164 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),Z5403,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2233,(R Z6550 u94 94),Z2233,Z2233⟩,⟨(R u57 Z2948 57),Z7268,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4398,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),Z5555,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2414 15),Z6793,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3255,(R (R Z7478 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z719 15),(R Z4669 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1793,(R Z5820 u112 112),Z1793,Z1793⟩,⟨Z2663,Z6964,Z2663,Z2663⟩,⟨Z3577,(R (R Z7666 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5182,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R (R Z7171 u64 64) u74 74) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u78 Z256 78),Z4281,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1271 121),(R Z5427 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u42 42),Z6646,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3010 57),Z7303,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4526 u103 103) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z5577,Z1505,Z1505⟩,⟨Z2456,(R Z6845 u94 94),Z2456,Z2456⟩,⟨Z3341,(R (R Z7521 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4700,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1836 4),(R Z5844 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,(R Z6995 u94 94),Z2689,Z2689⟩,⟨Z3613,(R (R Z7722 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1100 u54 54),(R Z5326 u91 91),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u106 Z2173 106),Z6374,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2909 u128 128),Z7198,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4304,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R (R Z5481 u91 91) u112 112),Z1316,Z1316⟩,⟨(R Z2320 u61 61),(R (R Z6688 u64 64) u128 128),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3072,Z7392,Z3072,Z3072⟩⟩,⟨⟨(R Z595 u74 74),Z4606,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u96 Z1583 96),(R Z5731 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z7575,Z3420,Z3420⟩⟩,⟨⟨Z895,(R Z5081 u112 112),Z895,Z895⟩,⟨(R u53 Z1885 53),(R Z5958 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2709,(R (R Z7036 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3686,(R Z7760 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1131 23),(R Z5383 u112 112),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2212,(R Z6454 u94 94),Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z7233,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4353 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1403,(R Z5500 u91 91),Z1403,Z1403⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6736 u74 74),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R Z3103 u128 128),Z7439,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4645,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5792,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6928,Z2608,Z2608⟩,⟨Z3534,(R (R Z7617 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5107,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R Z6097 u64 64) u128 128),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u117 Z2738 117),(R Z7089 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3791,(R (R Z7845 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5167,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u38 Z2042 38),Z6210,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u53 Z2808 53),(R (R Z7134 u74 74) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1223 96),Z5408,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2237,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z7280,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4406,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1469 u61 61),Z5561,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2418,(R Z6808 u94 94),Z2418,Z2418⟩,⟨(R Z3259 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4674,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1814 u103 103),Z5827,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2668,(R (R Z6970 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3585,(R (R Z7681 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5187,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6298,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z2881 u54 54) u64 64),Z7179,(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨Z281,(R Z4287 u112 112),Z281,Z281⟩,⟨Z1288,(R (R Z5456 u91 91) u103 103),Z1288,Z1288⟩,⟨(R u106 Z2272 106),Z6658,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3014 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4533 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5583,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2463,(R (R Z6862 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3355,(R Z7527 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),Z4710,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5851 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,Z7003,Z2694,Z2694⟩,⟨Z3641,(R (R Z7732 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3873,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1108,(R Z5333 u112 112),Z1108,Z1108⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z6400 u64 64) u128 128),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2916 57),(R Z7205 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4316 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5485 u91 91),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2325,(R (R Z6708 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3076,(R (R Z7410 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z632 78),(R Z4621 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1640 96),(R (R Z5735 u103 103) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,⟨Z3465,Z7585,Z3465,Z3465⟩⟩,⟨⟨Z903,Z5087,Z903,Z903⟩,⟨(R (R Z1919 u102 102) u103 103),Z6002,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2715,(R Z7048 u74 74),Z2715,Z2715⟩,⟨Z3716,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3954,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1146 23),Z5389,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2217,(R (R Z6490 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z7242,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4357 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),(R Z5507 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2402,Z6750,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7449 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4650 u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,(R Z5797 u112 112),Z1712,Z1712⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,⟨Z3542,(R (R Z7629 u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5111,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1984,(R Z6114 u74 74),Z1984,Z1984⟩,⟨(R u117 Z2742 117),(R Z7096 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3758,Z7820,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35609 ok35609)
